import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2458313 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 140754603065566) (lf 155655) (lf 155655)) (node (lf 97318121824421) (lf 136354072559706) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744829) (lf 6913024035)) (node (node (lf 139273) (lf 3178833) (lf 139273) (lf 139273)) (lf 12819226791) (lf 1044949476048404616) (lf 128108608659625)) (node (node (lf 119307280507029) (lf 14362402902) (lf 119307280507029) (lf 119307280507029)) (lf 104465551376534) (lf 5839151171) (lf 69826438291535)) (node (node (lf 53328528777241) (lf 11274977320) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311925) (lf 122610245066907) (lf 8389566549))) (node (node (node (lf 172037) (lf 3162371) (lf 172037) (lf 172037)) (node (lf 8560118009301034107016) (lf 138553901154406) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644359235) (lf 59930162274341)) (node (node (lf 14161191059) (lf 1106053) (lf 14161191059) (lf 14161191059)) (lf 3959857203) (lf 981897982156300482) (lf 16712016041)) (node (node (lf 10404368998033204142098) (lf 17046757502) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711622837) (lf 4280059004650550493204) (lf 140203773452495)) (node (node (lf 15235080355) (lf 125356405981236) (lf 15235080355) (lf 15235080355)) (lf 106115557138589) (lf 68725987057741) (lf 545000433077911608))) (node (node (node (lf 9740061023700435124228) (lf 3326221) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1053944578930204834) (lf 15369543875) (lf 1062975421309026468)) (node (node (lf 99516071190675) (lf 14362001413) (lf 99516071190675) (lf 99516071190675)) (lf 31339638579221) (lf 15906480325) (lf 1071985919098699946)) (node (node (lf 10805813403) (lf 14630920282) (lf 10805813403) (lf 10805813403)) (lf 136901614182553) (lf 999917878962176150) (lf 17248886961)) (node (node (lf 99517413531813) (lf 139650460008506) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 69825498701855) (lf 8523833435))) (node (node (node (lf 1679533) (lf 3162411) (lf 1679533) (lf 1679533)) (lf 15906349229) (lf 127007486173379) (lf 127008828350631)) (node (node (lf 10671546515) (lf 17046683653) (lf 10671546515) (lf 10671546515)) (lf 828761849185206420) (lf 16040714443) (lf 130307900350637)) (node (node (lf 4228112407) (lf 98966247473176) (lf 4228112407) (lf 4228112407)) (lf 102816351084699) (lf 14564384921) (lf 1007715)) (node (node (lf 127005338443943) (lf 15704342612) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866527) (lf 1144036915530088606) (lf 140754468831420)))) (node (node (node (node (lf 1204357) (lf 140203706269886) (lf 1204357) (lf 1204357)) (node (lf 101716705222823) (lf 15435874400) (lf 101716705222823) (lf 101716705222823)) (lf 106115557171377) (lf 15772459235)) (node (node (lf 1187977) (lf 3309923) (lf 1187977) (lf 1187977)) (lf 1450033) (lf 1663051) (lf 16712016103)) (node (node (lf 119307817394325) (lf 1106016) (lf 119307817394325) (lf 119307817394325)) (lf 66524816023605) (lf 14430134419) (lf 16040943823)) (node (node (lf 88521357631641) (lf 125355600674856) (lf 88521357631641) (lf 88521357631641)) (lf 68723570810909) (lf 999920078253867162) (lf 7852433461))) (node (node (node (lf 1220741) (lf 3227907) (lf 1220741) (lf 1220741)) (node (lf 102816082665643) (lf 139653681234026) (lf 102816082665643) (lf 102816082665643)) (lf 15235326147) (lf 4280131069392286416932)) (node (node (lf 14161240211) (lf 10200743941) (lf 14161240211) (lf 14161240211)) (lf 3959840787) (lf 7315529805) (lf 59930565173291)) (node (node (lf 102814874558611) (lf 11275477032) (lf 102814874558611) (lf 102814874558611)) (lf 12416524441) (lf 4353854988144777773078) (lf 17248936173)) (node (node (lf 1351717) (lf 138550545711156) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 139103053766861) (lf 136904835801273))) (node (node (node (lf 368657) (lf 3260687) (lf 368657) (lf 368657)) (lf 7315267629) (lf 1630279) (lf 61029942616135)) (node (node (lf 810733704834072708) (lf 786437) (lf 810733704834072708) (lf 810733704834072708)) (lf 4279914871868140961812) (lf 5436465223) (lf 59930565189677)) (node (node (lf 10805813397) (lf 15302008932) (lf 10805813397) (lf 10805813397)) (lf 4501284810151336230954) (lf 1777753) (lf 1153052362329948336)) (node (node (lf 6641602578041397330052) (lf 12885688384) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405487) (lf 69825364451359) (lf 8255135803))) (node (node (node (lf 647185) (lf 3277117) (lf 647185) (lf 647185)) (lf 7449485359) (lf 14027382981) (lf 1044962122311188646)) (node (node (lf 7895918115861830975622) (lf 10201653272) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416606375) (lf 8781650092566125297862) (lf 15906676941)) (node (node (lf 12819112095) (lf 117657945423896) (lf 12819112095) (lf 12819112095)) (lf 846779546229620890) (lf 1794139) (lf 811059)) (node (node (lf 15503515811) (lf 119861129461846) (lf 15503515811) (lf 15503515811)) (lf 1581121) (lf 53332690051105) (lf 2089087)))) (node (node (node (node (lf 1335431) (lf 17249067257) (lf 1335431) (lf 1335431)) (node (lf 101716705222821) (lf 17046683744) (lf 101716705222821) (lf 101716705222821)) (lf 9445602264933595545776) (lf 15504007363)) (node (node (lf 1204243) (lf 3178861) (lf 1204243) (lf 1204243)) (lf 11879702697) (lf 129206509478091) (lf 1908965)) (node (node (lf 7969822190145161576596) (lf 15436144742) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953443865) (lf 46734814781461) (lf 16040911023)) (node (node (lf 864779649745649808) (lf 138549740404776) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115557187741) (lf 1810525) (lf 8523800679))) (node (node (node (lf 188423) (lf 3211529) (lf 188423) (lf 188423)) (lf 129205167038635) (lf 14161633475) (lf 125909316706469)) (node (node (lf 46732801122323) (lf 12080021509) (lf 46732801122323) (lf 46732801122323)) (lf 12148170915) (lf 14027432139) (lf 130307900334251)) (node (node (lf 120407194820755) (lf 12483436602) (lf 120407194820755) (lf 120407194820755)) (lf 106115288703129) (lf 119311441748167) (lf 16040927409)) (node (node (lf 55528357437477) (lf 117660227125306) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697948) (lf 138553297944732) (lf 136904768684216))) (node (node (node (lf 1286289) (lf 3162391) (lf 1286289) (lf 1286289)) (lf 11611234469) (lf 12027736546106338197510) (lf 4353900032388126785574)) (node (node (lf 47830836387863) (lf 15435874309) (lf 47830836387863) (lf 47830836387863)) (lf 103915996995749) (lf 7449731143) (lf 68726792429613)) (node (node (lf 14832345237) (lf 15704662122) (lf 14832345237) (lf 14832345237)) (lf 105016045559979) (lf 66526963769431) (lf 1007733)) (node (node (lf 8412526040113757855876) (lf 136352327729216) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12953575583) (lf 140202699612375) (lf 563017031415988284))) (node (node (node (lf 1695889) (lf 3195205) (lf 1695889) (lf 1695889)) (lf 7449600047) (lf 14027382921) (lf 66527500755045)) (node (node (lf 31338296188951) (lf 12080701492) (lf 31338296188951) (lf 31338296188951)) (lf 12416508055) (lf 1712335) (lf 139104127590605)) (node (node (lf 14966579355) (lf 126454038577176) (lf 14966579355) (lf 14966579355)) (lf 68723839311931) (lf 4501428942933745811482) (lf 1859763)) (node (node (lf 57727112241189) (lf 128657222615126) (lf 57727112241189) (lf 57727112241189)) (lf 35738222010401) (lf 436900846807679008) (lf 572024230804963390)))) (node (node (node (node (lf 1597603) (lf 141304224751809) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123428) (lf 138553766936676) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602263833815416992) (lf 8634112179769926238370)) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (lf 12953460909) (lf 120410416439491) (lf 15638241449)) (node (node (lf 1269787) (lf 16644104312) (lf 1269787) (lf 1269787)) (lf 11511308769138242289688) (lf 3394597273064513765396) (lf 131407411994831)) (node (node (lf 12013838499) (lf 12080283700) (lf 12013838499) (lf 12013838499)) (lf 139100906021045) (lf 68725718605909) (lf 545000433883349080))) (node (node (node (lf 1237127) (lf 3195149) (lf 1237127) (lf 1237127)) (lf 129205167022243) (lf 55531042021443) (lf 130307497435301)) (node (node (lf 46732801187861) (lf 12885426181) (lf 46732801187861) (lf 46732801187861)) (lf 1466515) (lf 14027432133) (lf 1071986469458690250)) (node (node (lf 981871590655615122) (lf 1187924) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280857) (lf 122609976631447) (lf 17248919761)) (node (node (lf 125905424130211) (lf 126456320278586) (lf 125905424130211) (lf 125905424130211)) (lf 1564735) (lf 69825498701915) (lf 8389615723))) (node (node (node (lf 1417349) (lf 3244315) (lf 1417349) (lf 1417349)) (lf 12685025453) (lf 14430101703) (lf 131407277777095)) (node (node (lf 118207768879251) (lf 16643981317) (lf 118207768879251) (lf 118207768879251)) (lf 101716973625493) (lf 14966989007) (lf 15906726093)) (node (node (lf 2214846487) (lf 16912621692) (lf 2214846487) (lf 2214846487)) (lf 103916399583387) (lf 53332287332377) (lf 1007735)) (node (node (lf 96218610196643) (lf 14630469716) (lf 96218610196643) (lf 96218610196643)) (lf 12819325103) (lf 140202699579599) (lf 141304224653501))) (node (node (node (lf 1433759) (lf 3162439) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 15638077637) (lf 1621361843598295080)) (node (node (lf 3246879172297385738248) (lf 12886007872) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 104465954128038) (lf 6107603027) (lf 69826438324327)) (node (node (lf 8191210140627843104918) (lf 139648178307096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860077) (lf 121510733439179) (lf 8121131109)) (node (node (lf 3837174995301750325284) (lf 14630518874) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 292768064398032928) (lf 7181475939) (lf 141304358887647))))) (node (node (node (node (node (lf 548883) (lf 140754603065534) (lf 548883) (lf 548883)) (node (lf 101716168335525) (lf 138553095848026) (lf 101716168335525) (lf 101716168335525)) (lf 106115691389105) (lf 7181459523)) (node (node (lf 270353) (lf 3211601) (lf 270353) (lf 270353)) (lf 16040452263) (lf 1044953874094915720) (lf 16712016103)) (node (node (lf 119307817394327) (lf 14630469639) (lf 119307817394327) (lf 119307817394327)) (lf 1515577) (lf 5839151123) (lf 69826438291503)) (node (node (lf 53330676293661) (lf 117659019165736) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311917) (lf 122610245001371) (lf 8389566517))) (node (node (node (lf 303109) (lf 3187075) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 139653412798566) (lf 1400875) (lf 1400875)) (lf 13356277955) (lf 4280131071041755430980)) (node (node (lf 10403111059) (lf 1187845) (lf 10403111059) (lf 10403111059)) (lf 3557187619) (lf 1053955576194228418) (lf 1925227)) (node (node (lf 87421711769747) (lf 10200743953) (lf 87421711769747) (lf 87421711769747)) (lf 12953526441) (lf 1761367) (lf 140203773452463)) (node (node (lf 12013887651) (lf 126455917625396) (lf 12013887651) (lf 12013887651)) (lf 139101174472885) (lf 68725987057693) (lf 544999333566283832))) (node (node (node (lf 11342651529) (lf 3162383) (lf 11342651529) (lf 11342651529)) (lf 1053944579064422562) (lf 125907840311491) (lf 1062977070777794724)) (node (node (lf 99516339626131) (lf 14362386518) (lf 99516339626131) (lf 99516339626131)) (lf 31339638464533) (lf 15906611405) (lf 1941613)) (node (node (lf 10537361557) (lf 786449) (lf 10537361557) (lf 10537361557)) (lf 9150449853405299277976) (lf 972895731106496662) (lf 1153052362330144976)) (node (node (lf 125905692598437) (lf 12885590080) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705567) (lf 52232909938767) (lf 8523833403))) (node (node (node (lf 918828892453732484) (lf 3211569) (lf 918828892453732484) (lf 918828892453732484)) (lf 8707709976289488486564) (lf 127008023044291) (lf 131407143297191)) (node (node (lf 118208171532435) (lf 17046741118) (lf 118208171532435) (lf 118208171532435)) (lf 846776247694688404) (lf 14966972615) (lf 139104127639757)) (node (node (lf 6375858207) (lf 102264782405656) (lf 6375858207) (lf 6375858207)) (lf 855787295844221098) (lf 136903762043033) (lf 1007699)) (node (node (lf 15503532199) (lf 16643981396) (lf 15503532199) (lf 15503532199)) (lf 17114325167) (lf 1144036915530023070) (lf 140754468700348)))) (node (node (node (node (lf 1335429) (lf 141304359002361) (lf 1335429) (lf 1335429)) (node (lf 97318121824393) (lf 15704342624) (lf 97318121824393) (lf 97318121824393)) (lf 141300197728441) (lf 15369789635)) (node (node (lf 1319057) (lf 3178857) (lf 1319057) (lf 1319057)) (lf 11215908654132681342992) (lf 12175328513094859710530) (lf 136904835915945)) (node (node (lf 119309428007061) (lf 15301640199) (lf 119309428007061) (lf 119309428007061)) (lf 31339638497305) (lf 14698569923) (lf 16040943791)) (node (node (lf 106113677910169) (lf 126455112319016) (lf 106113677910169) (lf 106113677910169)) (lf 95507501207548606221221916) (lf 999920078253801626) (lf 8523817079))) (node (node (node (lf 1351813) (lf 3326211) (lf 1351813) (lf 1351813)) (node (lf 129204361732267) (lf 138555109113976) (lf 129204361732267) (lf 129204361732267)) (lf 13624729795) (lf 128108474425541)) (node (node (lf 7748434236364146507923) (lf 10201636888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11289668610479358230546) (lf 6241755205) (lf 131407546245323)) (node (node (lf 120407060603027) (lf 12080021521) (lf 120407060603027) (lf 120407060603027)) (lf 16711622825) (lf 4353827965996922093590) (lf 16040960209)) (node (node (lf 29139809902627) (lf 139650057355316) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971869) (lf 139103053766813) (lf 140754200363224))) (node (node (node (lf 630801) (lf 3326223) (lf 630801) (lf 630801)) (lf 7315234853) (lf 56630687883331) (lf 61029808365639)) (node (node (lf 810733705035423876) (lf 1089632) (lf 810733705035423876) (lf 810733705035423876)) (lf 4279896855820162596884) (lf 6376005711) (lf 68726792478797)) (node (node (lf 12684894365) (lf 15435874321) (lf 12684894365) (lf 12684894365)) (lf 4501284810151336230938) (lf 53332287348821) (lf 1153052362061512880)) (node (node (lf 8412490009117514285188) (lf 125357211287616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691405471) (lf 69825364418639) (lf 2072701))) (node (node (node (lf 9961593105864873607174) (lf 3277119) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468971) (lf 14564253893) (lf 1071984270166769830)) (node (node (lf 1253401) (lf 11274616839) (lf 1253401) (lf 1253401)) (lf 12416606359) (lf 1712209) (lf 15906676909)) (node (node (lf 14966595743) (lf 119856968712216) (lf 14966595743) (lf 14966595743)) (lf 855786745484361882) (lf 52233044189211) (lf 679987)) (node (node (lf 15503581351) (lf 14362083414) (lf 15503581351) (lf 15503581351)) (lf 35738356260921) (lf 436900847076180048) (lf 69826438225983)))) (node (node (node (node (lf 1597575) (lf 141304358969537) (lf 1597575) (lf 1597575)) (node (lf 97318121808009) (lf 126459138850916) (lf 97318121808009) (lf 97318121808009)) (lf 9445602264933595545760) (lf 15504007331)) (node (node (lf 1812111379) (lf 3342701) (lf 1812111379) (lf 1812111379)) (lf 12953460911) (lf 120410282221763) (lf 15638241449)) (node (node (lf 7969822186296669536392) (lf 15704342535) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023593) (lf 51133264076821) (lf 17114718415)) (node (node (lf 864779649745617040) (lf 139649252048936) (lf 864779649745617040) (lf 864779649745617040)) (lf 139101174472891) (lf 53332555817045) (lf 8523800663))) (node (node (node (lf 319495) (lf 3227913) (lf 319495) (lf 319495)) (lf 102816082649251) (lf 8338874188302428700867) (lf 130307766132933)) (node (node (lf 29139004497941) (lf 12080685108) (lf 29139004497941) (lf 29139004497941)) (lf 12148170899) (lf 13758980293) (lf 131407411962059)) (node (node (lf 120409073901723) (lf 12885426193) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184565) (lf 119311441748119) (lf 17248936145)) (node (node (lf 55528894308389) (lf 119859250413626) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401632412) (lf 138553297830044) (lf 1153058409375531192))) (node (node (node (lf 1417361) (lf 3211543) (lf 1417361) (lf 1417361)) (lf 12684992683) (lf 13893165251) (lf 4353927053985891008550)) (node (node (lf 10256524826167014998022) (lf 15436128358) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 103915996995733) (lf 7449862223) (lf 13429788191944442740780)) (node (node (lf 14832607389) (lf 16643981329) (lf 14832607389) (lf 14832607389)) (lf 105016045559963) (lf 53332287348761) (lf 958563)) (node (node (lf 1368103) (lf 138551351017536) (lf 1368103) (lf 1368103)) (lf 17114341567) (lf 122610245099679) (lf 4612235521360850026556))) (node (node (node (lf 1302663) (lf 3227973) (lf 1302663) (lf 1302663)) (lf 11879702699) (lf 15638143175) (lf 57731273498665)) (node (node (lf 31338296188949) (lf 12482723847) (lf 31338296188949) (lf 31338296188949)) (lf 12819259543) (lf 1712333) (lf 139104127590573)) (node (node (lf 12819095703) (lf 128653061865496) (lf 12819095703) (lf 12819095703)) (lf 33539064504365) (lf 122610379350227) (lf 1728691)) (node (node (lf 26940786647049) (lf 136353804124246) (lf 26940786647049) (lf 26940786647049)) (lf 2398355985748246003744) (lf 436899747296051232) (lf 572024230268092478)))) (node (node (node (node (lf 873787397950718084) (lf 17249050817) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560081976655523119240) (lf 139653278580836) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1597507) (lf 1876069)) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (lf 12953460905) (lf 129206509461699) (lf 2040041)) (node (node (lf 50031738724379) (lf 16912449543) (lf 50031738724379) (lf 50031738724379)) (lf 12953526453) (lf 4280059004650550607892) (lf 131407411994799)) (node (node (lf 15235063971) (lf 117659824472116) (lf 15235063971) (lf 15235063971)) (lf 139100906021037) (lf 53332555767885) (lf 545000433883349048))) (node (node (node (lf 1368199) (lf 3244301) (lf 1368199) (lf 1368199)) (lf 837765199746654370) (lf 55531042086981) (lf 1062977070778040516)) (node (node (lf 83417800140907063963435012) (lf 12885991488) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12550824099) (lf 14832771277) (lf 1071986469458690218)) (node (node (lf 1286173) (lf 14362001425) (lf 1286173) (lf 1286173)) (lf 106115288604825) (lf 118211661586583) (lf 17248919729)) (node (node (lf 99517413499043) (lf 128655343566906) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956091) (lf 69825498701911) (lf 8389615707))) (node (node (node (lf 1679493) (lf 3277083) (lf 1679493) (lf 1679493)) (lf 15906250925) (lf 15503843527) (lf 131407277777063)) (node (node (lf 10671562903) (lf 16644087928) (lf 10671562903) (lf 10671562903)) (lf 103915996881045) (lf 16040730831) (lf 15906726061)) (node (node (lf 4228128799) (lf 17046683665) (lf 4228128799) (lf 4228128799)) (lf 105015911276715) (lf 66526426865689) (lf 974947)) (node (node (lf 11342766243) (lf 786516) (lf 11342766243) (lf 11342766243)) (lf 12819325087) (lf 140202699579551) (lf 141304224522429))) (node (node (node (lf 1695903) (lf 3211591) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 15638143173) (lf 15638257893)) (node (node (lf 3246879176145877778440) (lf 688135) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 104465954128022) (lf 5704933443) (lf 61030076833839)) (node (node (lf 1318945) (lf 98967321215016) (lf 1318945) (lf 1318945)) (lf 68723570860061) (lf 121510733439131) (lf 8121131093)) (node (node (lf 3837174991453258285064) (lf 125358956118106) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 292766964886405152) (lf 6778806339) (lf 141304358887615))))) (node (node (node (node (node (lf 548899) (lf 140754602934462) (lf 548899) (lf 548899)) (node (lf 92919941079177) (lf 139652607492186) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744817) (lf 106993846205060452603936802)) (node (node (lf 401425) (lf 3342673) (lf 401425) (lf 401425)) (lf 16040583343) (lf 1044953874766020744) (lf 1908967)) (node (node (lf 101715094462601) (lf 14630838362) (lf 101715094462601) (lf 101715094462601)) (lf 35737953542185) (lf 14698602707) (lf 16040943847)) (node (node (lf 53330676293657) (lf 119858042454056) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311901) (lf 120410684874907) (lf 7852564565))) (node (node (node (lf 565253) (lf 3195139) (lf 565253) (lf 565253)) (node (lf 58827831894059) (lf 136355146301546) (lf 58827831894059) (lf 58827831894059)) (lf 13624713411) (lf 4280131071041755430948)) (node (node (lf 14161207443) (lf 1089553) (lf 14161207443) (lf 14161207443)) (lf 3557187603) (lf 1679437) (lf 61030211084387)) (node (node (lf 102815008792731) (lf 10201735192) (lf 102815008792731) (lf 102815008792731)) (lf 12953526425) (lf 52232641470535) (lf 9372022478413690945710)) (node (node (lf 15235113123) (lf 128654940913716) (lf 15235113123) (lf 15235113123)) (lf 139101174472877) (lf 68725718556749) (lf 141303956185305))) (node (node (node (lf 6198790635083801870468) (lf 3211535) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1417261) (lf 15369609413) (lf 1892455)) (node (node (lf 99516339658901) (lf 14630469637) (lf 99516339658901) (lf 99516339658901)) (lf 2213861519564692815892) (lf 8707854109071898132676) (lf 68726792478821)) (node (node (lf 12684861595) (lf 1187936) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 999917878962077846) (lf 1153052362330144944)) (node (node (lf 125906229469349) (lf 117660629778496) (lf 125906229469349) (lf 125906229469349)) (lf 11732417495893935505438) (lf 69825364451415) (lf 8255266907))) (node (node (node (lf 253969) (lf 3162419) (lf 253969) (lf 253969)) (lf 1433647) (lf 127008023109831) (lf 1071984270166999238)) (node (node (lf 14429642899) (lf 1187975) (lf 14429642899) (lf 14429642899)) (lf 846777897163456660) (lf 16040714439) (lf 139104127639725)) (node (node (lf 10805829787) (lf 105563317338136) (lf 10805829787) (lf 10805829787)) (lf 855787295844221082) (lf 16711884953) (lf 1007667)) (node (node (lf 11745419427) (lf 16912449620) (lf 11745419427) (lf 11745419427)) (lf 17114325151) (lf 1144036915261587614) (lf 139104060407996)))) (node (node (node (node (lf 1597573) (lf 17249067261) (lf 1597573) (lf 1597573)) (node (lf 128104984289447) (lf 16643981408) (lf 128104984289447) (lf 128104984289447)) (lf 106115557105825) (lf 15369789603)) (node (node (lf 1450129) (lf 3260777) (lf 1450129) (lf 1450129)) (lf 11879702701) (lf 113813212455107) (lf 15638257833)) (node (node (lf 6789122479188201341064) (lf 15301927012) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279119913) (lf 14698569875) (lf 17114718439)) (node (node (lf 106113677893785) (lf 128654135607336) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187765) (lf 990912328639266970) (lf 8121147495))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 102815948431523) (lf 139654620758136) (lf 102815948431523) (lf 102815948431523)) (lf 14161600707) (lf 128108474425509)) (node (node (lf 1220629) (lf 11274616837) (lf 1220629) (lf 1220629)) (lf 1482931) (lf 7315497029) (lf 131407546245291)) (node (node (lf 120409073885339) (lf 12080783412) (lf 120409073885339) (lf 120409073885339)) (lf 16711622809) (lf 4353854988144777674774) (lf 16040960177)) (node (node (lf 55528894275619) (lf 105565599039546) (lf 55528894275619) (lf 55528894275619)) (lf 7084401006900703232156) (lf 138553297944780) (lf 140754200363192))) (node (node (node (lf 630813) (lf 3227925) (lf 630813) (lf 630813)) (lf 7315365933) (lf 56630687948871) (lf 4353927054535982596166)) (node (node (lf 1237015) (lf 15301640197) (lf 1237015) (lf 1237015)) (lf 4279914870218672078868) (lf 7449747535) (lf 68726792478765)) (node (node (lf 14832378013) (lf 15436226662) (lf 14832378013) (lf 14832378013)) (lf 4501275802401721630746) (lf 66526426882133) (lf 1153051262549885104)) (node (node (lf 8412526037914533249156) (lf 126456722931776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200686117051) (lf 69825364418591) (lf 563017031416119388))) (node (node (node (lf 1302673) (lf 3350935) (lf 1302673) (lf 1302673)) (lf 4228243495) (lf 15637995717) (lf 1071983720075411622)) (node (node (lf 18143619768341) (lf 11275395112) (lf 18143619768341) (lf 18143619768341)) (lf 12819308711) (lf 1513254010252525584) (lf 16980484301)) (node (node (lf 10671579287) (lf 10201333784) (lf 10671579287) (lf 10671579287)) (lf 1548349) (lf 4501428942933745877066) (lf 4501537042519412064306)) (node (node (lf 8486285992611741450374) (lf 125358687682646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356260897) (lf 436900847076180000) (lf 572024230805094494)))) (node (node (node (node (lf 1335443) (lf 17249067201) (lf 1335443) (lf 1335443)) (node (lf 101716705222793) (lf 128658162139236) (lf 101716705222793) (lf 101716705222793)) (lf 9445602264933595480224) (lf 15772442819)) (node (node (lf 3422724115) (lf 3285391) (lf 3422724115) (lf 3422724115)) (lf 106114751766697) (lf 129206375243971) (lf 16712016101)) (node (node (lf 7969822190145161576584) (lf 15704580202) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023577) (lf 51132995510293) (lf 17114718383)) (node (node (lf 11208532131) (lf 102266661453876) (lf 11208532131) (lf 11208532131)) (lf 103916399665325) (lf 68725987057755) (lf 7986798679))) (node (node (node (lf 581639) (lf 3326217) (lf 581639) (lf 581639)) (lf 129204361715875) (lf 1613893) (lf 130307766132901)) (node (node (lf 46731190542357) (lf 12482723845) (lf 46731190542357) (lf 46731190542357)) (lf 1532083) (lf 14832738507) (lf 131407411765419)) (node (node (lf 120409073868947) (lf 12886089792) (lf 120409073868947) (lf 120409073868947)) (lf 101716973658265) (lf 122610110881991) (lf 17248919785)) (node (node (lf 55528894341157) (lf 12483035194) (lf 55528894341157) (lf 55528894341157)) (lf 9298010295745849426076) (lf 1826911) (lf 1153058409375531192))) (node (node (node (lf 1679505) (lf 3227927) (lf 1679505) (lf 1679505)) (lf 15906218155) (lf 14430036163) (lf 128108608643271)) (node (node (lf 10256777031044682629126) (lf 15704342533) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 103916265447589) (lf 14027448523) (lf 15906726117)) (node (node (lf 8117414157133615939732) (lf 16644186232) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399648939) (lf 66526426882073) (lf 958547)) (node (node (lf 56627600613411) (lf 139650862661696) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117039) (lf 140202699612367) (lf 563013732344234044))) (node (node (node (lf 1433735) (lf 3293509) (lf 1433735) (lf 1433735)) (lf 11879702695) (lf 15637995657) (lf 66527500754985)) (node (node (lf 3246771085906328846344) (lf 12483354682) (lf 3246771085906328846344) (lf 3246771085906328846344)) (lf 12013854871) (lf 1728595) (lf 9298226494919463764140)) (node (node (lf 14966579351) (lf 136349643374616) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 122610379350219) (lf 15168323762)) (node (node (lf 57727112224777) (lf 138552827412566) (lf 57727112224777) (lf 57727112224777)) (lf 292768064666533936) (lf 1859683) (lf 572022031244836926)))) (node (node (node (node (lf 1089541) (lf 17249018049) (lf 1089541) (lf 1089541)) (node (lf 8560118005452542083208) (lf 128658296356966) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4765294659) (lf 59930430971973)) (node (node (lf 10403094675) (lf 1105925) (lf 10403094675) (lf 10403094675)) (lf 7084346957107568115856) (lf 129207314800843) (lf 16712016041)) (node (node (lf 50031738707987) (lf 16912539772) (lf 50031738707987) (lf 50031738707987)) (lf 12416622761) (lf 4280040988602572242964) (lf 140203773485263)) (node (node (lf 11476983971) (lf 119858847760436) (lf 11476983971) (lf 11476983971)) (lf 139100906021021) (lf 68725987057749) (lf 545000433883217976))) (node (node (node (lf 1630343) (lf 3260685) (lf 1630343) (lf 1630343)) (lf 1053937981860438178) (lf 11953940561512599404548) (lf 1062977070778040484)) (node (node (lf 83418980732527781374738436) (lf 688133) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12550824083) (lf 15906513101) (lf 1071986469458493610)) (node (node (lf 2214830107) (lf 14362484822) (lf 2214830107) (lf 2214830107)) (lf 136902151184553) (lf 122609976533143) (lf 15906513073)) (node (node (lf 125905692565667) (lf 136351925076026) (lf 125905692565667) (lf 125905692565667)) (lf 69823350956079) (lf 53332690001951) (lf 8389615675))) (node (node (node (lf 1417373) (lf 3178785) (lf 1417373) (lf 1417373)) (lf 12684992677) (lf 15503909063) (lf 131407143526599)) (node (node (lf 118208171548823) (lf 16912449541) (lf 118208171548823) (lf 118208171548823)) (lf 846777897163571364) (lf 13893198023) (lf 139104127639781)) (node (node (lf 6375612447) (lf 17046839422) (lf 6375612447) (lf 6375612447)) (lf 105015911276699) (lf 66526963769369) (lf 974931)) (node (node (lf 127004935774371) (lf 15301640276) (lf 127004935774371) (lf 127004935774371)) (lf 17114325179) (lf 1144036915530088654) (lf 139104127525053))) (node (node (node (lf 1695919) (lf 3342663) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 1044953874766020804) (lf 136904835916005)) (node (node (lf 3246879176145877762056) (lf 1106004) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 101167016493206) (lf 5704933395) (lf 69826438324303)) (node (node (lf 53328528793625) (lf 102265856147496) (lf 53328528793625) (lf 53328528793625)) (lf 35738221977645) (lf 121510733373595) (lf 8121131061)) (node (node (lf 3837174995301750325256) (lf 126458467762266) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115691421873) (lf 6778806307) (lf 141304358756543))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1153061708313116862) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104447402149) (lf 15301640288) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744801) (lf 15504023779)) (node (node (lf 663569) (lf 3318163) (lf 663569) (lf 663569)) (lf 8781505959783715651750) (lf 1044953874766004360) (lf 15638257833)) (node (node (lf 119309428007063) (lf 786439) (lf 119309428007063) (lf 119309428007063)) (lf 35737953542169) (lf 14430134467) (lf 17114718443)) (node (node (lf 87045020344130017658339344) (lf 11275075624) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570810925) (lf 999920078253867210) (lf 7852564533))) (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (node (lf 10994736874783114616866) (lf 138554169589866) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14161584323) (lf 4280113054993776934948)) (node (node (lf 12013756563) (lf 1187973) (lf 12013756563) (lf 12013756563)) (lf 3959840803) (lf 5436448837) (lf 61030211084331)) (node (node (lf 120407194837147) (lf 11274616849) (lf 120407194837147) (lf 120407194837147)) (lf 16711688377) (lf 4353854988144777773126) (lf 16040960233)) (node (node (lf 8338730055520019054755) (lf 136351522422836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472861) (lf 68725718556701) (lf 141303956054201))) (node (node (node (lf 237585) (lf 3244303) (lf 237585) (lf 237585)) (lf 7315234859) (lf 1026932878448541828) (lf 61029942616163)) (node (node (lf 702645114753925252) (lf 14630821978) (lf 702645114753925252) (lf 702645114753925252)) (lf 4279914871868140961828) (lf 1695823) (lf 59930565189709)) (node (node (lf 14832345243) (lf 15301640209) (lf 14832345243) (lf 14832345243)) (lf 34638710399003) (lf 999917328870719638) (lf 1071986469257216176)) (node (node (lf 125906229502117) (lf 119859653066816) (lf 125906229502117) (lf 125906229502117)) (lf 12953575611) (lf 69825364451407) (lf 8255266875))) (node (node (node (lf 385041) (lf 3277113) (lf 385041) (lf 385041)) (lf 3288719399) (lf 8486466157489704943750) (lf 1071984270166999206)) (node (node (lf 14429708439) (lf 10200743943) (lf 14429708439) (lf 14429708439)) (lf 12819308723) (lf 16040845519) (lf 16980484325)) (node (node (lf 10805829783) (lf 10201235480) (lf 10805829783) (lf 10805829783)) (lf 855787295844155546) (lf 136354006220952) (lf 811091)) (node (node (lf 127005338427555) (lf 17046683732) (lf 127005338427555) (lf 127005338427555)) (lf 9371810785588751483038) (lf 53332690051161) (lf 1153060608667254972)))) (node (node (node (node (lf 1204359) (lf 141304359002305) (lf 1204359) (lf 1204359)) (node (lf 128105521160359) (lf 16912449632) (lf 128105521160359) (lf 128105521160359)) (lf 7121298999747529801888) (lf 15772475619)) (node (node (lf 1712273) (lf 3309929) (lf 1712273) (lf 1712273)) (lf 106114751783081) (lf 120410416455883) (lf 16712016101)) (node (node (lf 7969714099905612644488) (lf 15435874311) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279119897) (lf 981902380672499858) (lf 16040911055)) (node (node (lf 725166411895472272) (lf 136350717116456) (lf 725166411895472272) (lf 725166411895472272)) (lf 106115557187757) (lf 999919527894007962) (lf 8121147479))) (node (node (node (lf 73735) (lf 3178761) (lf 73735) (lf 73735)) (node (lf 129204227498147) (lf 139654889193596) (lf 129204227498147) (lf 129204227498147)) (lf 15235342531) (lf 130307497681093)) (node (node (lf 29138736029715) (lf 11275378728) (lf 29138736029715) (lf 29138736029715)) (lf 12550840499) (lf 7315628109) (lf 130307900334283)) (node (node (lf 102815008776339) (lf 12482723857) (lf 102815008776339) (lf 102815008776339)) (lf 106115288703145) (lf 4353854987594686316566) (lf 17248936169)) (node (node (lf 29140078370853) (lf 12482936890) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697964) (lf 121510666272924) (lf 140754200232120))) (node (node (node (lf 9887797121271134814212) (lf 3277077) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879686315) (lf 12027664488512300269574) (lf 4353927054535982596134)) (node (node (lf 47830433718291) (lf 15301910628) (lf 47830433718291) (lf 47830433718291)) (lf 4279914871868140847124) (lf 6375989319) (lf 68726792429645)) (node (node (lf 12684861589) (lf 15704342545) (lf 12684861589) (lf 12684861589)) (lf 4501284809600976371738) (lf 48934106603545) (lf 974965)) (node (node (lf 8412526040113556504708) (lf 128655746220096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12953575599) (lf 122610245099727) (lf 563017031416119356))) (node (node (node (lf 1433745) (lf 3178821) (lf 1433745) (lf 1433745)) (lf 7449468967) (lf 14564335815) (lf 1908841)) (node (node (lf 18143619768329) (lf 12080021511) (lf 18143619768329) (lf 18143619768329)) (lf 12819308695) (lf 14027448525) (lf 16980484269)) (node (node (lf 12819095707) (lf 125354526933016) (lf 12819095707) (lf 12819095707)) (lf 35738222026805) (lf 4501428942933745877018) (lf 1859795)) (node (node (lf 1384489) (lf 126458199326806) (lf 1384489) (lf 1384489)) (lf 35738356228129) (lf 436900847076114464) (lf 572024230805094462)))) (node (node (node (node (lf 1597587) (lf 17249050873) (lf 1597587) (lf 1597587)) (node (lf 6789194545579406164104) (lf 136354743648356) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933327044768) (lf 15772442787)) (node (node (lf 5570207763) (lf 3252619) (lf 5570207763) (lf 5570207763)) (lf 11879686313) (lf 129207314784459) (lf 136904835899561)) (node (node (lf 7969822190145161560200) (lf 16643981319) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279021593) (lf 4280059004650550607940) (lf 140203773485287)) (node (node (lf 11476967587) (lf 105565196386356) (lf 11476967587) (lf 11476967587)) (lf 103916399665309) (lf 51133398294605) (lf 2039929))) (node (node (node (lf 1122439) (lf 3178765) (lf 1122439) (lf 1122439)) (lf 129205167055019) (lf 46734412128323) (lf 128108474179749)) (node (node (lf 46732801155093) (lf 12483338298) (lf 46732801155093) (lf 46732801155093)) (lf 1466531) (lf 15906480331) (lf 129207851638955)) (node (node (lf 837756402579759250) (lf 688145) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280873) (lf 122610110881943) (lf 15906709681)) (node (node (lf 99517145063587) (lf 125356808634426) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808193998979228) (lf 53332690034775) (lf 8523849851))) (node (node (node (lf 1286277) (lf 3277079) (lf 1286277) (lf 1286277)) (lf 11879686309) (lf 15503777987) (lf 128108608643239)) (node (node (lf 10268893331) (lf 15704563818) (lf 10268893331) (lf 10268893331)) (lf 103916265447573) (lf 14027448519) (lf 16980484331)) (node (node (lf 1302559) (lf 16912449553) (lf 1302559) (lf 1302559)) (lf 103916399648923) (lf 66526963769429) (lf 958515)) (node (node (lf 56628003282983) (lf 14362001492) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117023) (lf 140202699612319) (lf 141304224653533))) (node (node (node (lf 1695879) (lf 3342661) (lf 1695879) (lf 1695879)) (lf 12819243183) (lf 14564335813) (lf 66527500738601)) (node (node (lf 3246879176145877778452) (lf 12885426183) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 12819161239) (lf 5839167571) (lf 1957999)) (node (node (lf 14966841503) (lf 138548666662936) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 122610379350171) (lf 8389599349)) (node (node (lf 2066251531580122365960) (lf 139652339056726) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 292768064666533920) (lf 6913040483) (lf 4686022498755334094910)))) (node (node (node (node (lf 73733) (lf 1157564759124410560) (lf 73733) (lf 73733)) (node (lf 8560118009301034123400) (lf 136354877866086) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5570617411) (lf 57731139018789)) (node (node (lf 12013707411) (lf 1089543) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 129207314768067) (lf 1908905)) (node (node (lf 10404224882845128286226) (lf 17046683655) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12416622745) (lf 4280059003001081724948) (lf 140203773485231)) (node (node (lf 12013854883) (lf 12080382004) (lf 12013854883) (lf 12013854883)) (lf 106115557138605) (lf 53332555767837) (lf 4464643554372395663416))) (node (node (node (lf 9739988966106397196292) (lf 3293453) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1053944579064430763) (lf 13758931139) (lf 1044961022799544484)) (node (node (lf 86321931657363) (lf 1089620) (lf 86321931657363) (lf 86321931657363)) (lf 1482805) (lf 14832738501) (lf 1062978719843958954)) (node (node (lf 4093878299) (lf 14630469649) (lf 4093878299) (lf 4093878299)) (lf 136902151184537) (lf 999917878962176198) (lf 17248886993)) (node (node (lf 125906229436579) (lf 138550948364346) (lf 125906229436579) (lf 125906229436579)) (lf 69823350956063) (lf 69825498701903) (lf 8523833451))) (node (node (node (lf 1679517) (lf 3277089) (lf 1679517) (lf 1679517)) (lf 15906218149) (lf 118211393151171) (lf 131407143526567)) (node (node (lf 14429659287) (lf 16912523388) (lf 14429659287) (lf 14429659287)) (lf 846777897163571348) (lf 14966972619) (lf 130307900350669)) (node (node (lf 6375596059) (lf 92369177608216) (lf 6375596059) (lf 6375596059)) (lf 105015911211163) (lf 16711885015) (lf 974899)) (node (node (lf 11745435815) (lf 15435874388) (lf 11745435815) (lf 11745435815)) (lf 140200551866543) (lf 1004422578034032798) (lf 140754468831452))) (node (node (node (lf 927837191354318982) (lf 3342667) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 972891882010476680) (lf 15638257893)) (node (node (lf 88520954929301) (lf 14362001415) (lf 88520954929301) (lf 88520954929301)) (lf 104465954029718) (lf 6107619411) (lf 69826438324271)) (node (node (lf 53330676293663) (lf 105564391079976) (lf 53330676293663) (lf 53330676293663)) (lf 35738221977629) (lf 122610245066955) (lf 8389566565)) (node (node (lf 3837174995301750308872) (lf 128657491050586) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691421857) (lf 7181492323) (lf 140203773386943))))))
set_option maxRecDepth 524288 in
private def p2458313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f8255cc77d0f3d2ade1508377058d2ad625f8062956717dc3124ab189f21db2552c4b515492abe31f863d09821bac0314a9b89ca2a6a556c2390d812aae3bd879895531c143604aa38f161fba54ec6c514a12a6e142807e951b20444004a5d8c26006a528c78314a10d6e1ad8a0b0f72283c3df8a11153629745468aa315360d6c50587bf14221ee450787c513f2251448488cb073a0e6c0318aa90b16123c54e880895530d6c5058a8d15461efc508835310112a361ad8a0b0f72283c3df8a11128a1f144fc8aa312122a341ef8a92954f0c0417c832d01d12a8e1ad8a0b0f7e284455187c513f224244a2871515192a8e54d835b14161efc50887b9141e1f144fc894512122a8c3fd8a9d09c2162c1a987e2954b12dc3ef43578ee60d5c2c44aa386b6282c3df8a110f72283c550c80d10092a7e1148366953b0f841ef807e95370ad41ad8a0b0f72283c3e289f90b52251446585ab00c60e6c3df8a1115360d8c12a8a7e95370d6c50587bf07ba284254cc6130ee92a5e3068774952b1c4c54b4a8b92da02dc4cf4a4b9496001a53ac0ad0a350d6e1ad8a95142129b61f085db10110d6e5458a0f06b629b411b82390462251448488cb0f8229d44fc849f093a125c539801b00fe018c09a82bd0b562a4254aca8b141e29b41ad86b5046e25144848a9507c201fc26f8a97901a200254aca6d06b62a2c50786b5152720344014a8b86b629b411b82390462251448488cb0f6e1eec50889f9093e127424b8a73003601fc0318a8b026a0af41f0815306c92a461b281770b112a2e1ad8a6d046e08e44a2890911961edc3dd8a1113f2127c546801b14ef04d42c44a7187ba0d921adc8cb121229b411c835b14e627e43dd8a0f0ede29c436b86b894e3232c4848a6d04720d6c53989f90f821c1c508435b94da08dc11889451212232c1ad8a7114221edc3e08a0f13f204cc09a812d00fe29a452d80630d7216a4273858694e30d6c53682370462251448488cb14ee283c3dd89f9026604d40968a8d14e229a40318587150f130c35c4a7786b629b41af8a8686b729dc1ad858f13f21f045088a8587ba202253bc909128a2a141ad858f13f21f045088a7107c22a3a356c5490a7e28d21adca8514da08dc11c823114ee27e43e087bb1422283c54586ad06b62a443fe87e295232a14547c2b506c91ab635687f90fc12a2e3b886b10fc21ff41b2435b8d721f5c401835b0ee929de4a28909119616345468a110f6e283c53b85ab00c52a1653682370472251448488cb06b22a145088a8b141e1eec4fc8a730b1e2a362eb85d500fd2a2e5428a1114da0d445434a898c1e1dd2543c80d0e0e200a51dca3b14192a165368359047208c44a2890911961edc3e08a0f13f20e74540c06314ef16a42c68a738a1a142c00d4a6d928a232c5368a730ede1dc41b48a77150228443db87c1141e27e41ce839b0b1a2a0e2d48062950329dc5368a730ee20da41b5876f128a242446583e107be29c403f86bd150e283c3dd89f90baa163a53bca6d14e61dc41b4836b128a24244658a7514220f841ef807f092212745404a7394da251448488cb14e628445448a710d8229dc1b4836705760af4541801a94ef24244a28a7314222a2453886c10d7629b44658a87150a283c3dd89f9093a01fc1ef8a7706d52a265398a1114da251448488cb07c20d9c1b5877305760af400d8a850d7e2a1c50787bb13f2175c2c74a87873a296a542c9451196127c24a8a8193f21eec507839d0736018a539ca6d128a242446587b70f82283c4fc8a73093e29d41b48a7785760af400d4a758f6e283c1ce8a7694e71afc52d839d0b560da43b9858c94db251448488cb14e605145368133026a29a453d8a7114221edc53b8a0f14b629d253dc6bb0d82098425b806294db29cc0a28945119627e453d87bb14d929ce4a288cb14e604d409489f90f821eec5088a0f14b629fe40687e094e7251448488cb14d22a14099812d14e6006c15d836314fe1aec3608a5b093a283c03f87b715012a16465890913f21f045088a8500360aec5314a85950a232c4848a69056a0d8c53f8a830d812a164fc87c114220f8452f4a73928a24244658133025a29ac24f8a5b0d82283c3db8a7295072514484849f093627e403f87c115030f7c5084a7f82de251448488cb050a01fc38e84e1142229d43db87c1141e27e40968a5a94f727e43dd8a0f14ea251446581450736018c25a8a7a94fb1c1c35d4a7b93f21eec50787c1142229e640687de94ef251446587b70f82283c4fc839b092e018a53ac9451212232c35f86bd0c2a185c00d8135025e27e43e08a73942229c638f871d00fd29be4228827809e209c41c4a6d94b6283a410c821000d29ae30a849f0d7d29a630a86170035299e05c8a65800e013c4108899106d298e1ee836294c3202c4004a5f856a0d8a52ec80d0fc5296e37286e300c5296624e85d50b0d295e157838d06c929563be82c694a71dc451f4a5187021f3a527c45d0a7d293624c8432949701ac412889b10892926422806a8f4710a421286b88f431e8c3a787a0948f141c284801a948b07743344a4381be150a520c45d147f078c3344a3d8ef61e7251dca3b0ef6276a51dc79d146b28d451cca3713ae15444ed4a378aae15344f54a3593c627cc2a58a0c94671e643bc877b13b928c609b800900c5) (q (ReplayFast.packedGroup 6 0x2b9c42e88a991b221ac3b18751004a00843d8854915e1217646c886b0eca1d4442e88a90046008419c8ae890d7236456f886b0606217445488c18aca1eba435cadf11b22cbc435830310ba22a406687b10ac622f446488c10f121e0445888dd1016238457f8b369663158c3d84b2f91b22b7c1818ae110ba22a43d885490ac62dac4604aed8e0e2a3256fc8d915be22c45c98aec96571a543d84aed91b22cbc5b58aed0a922caa597c8d911822bb442e88a90ac62cae3d88ae18cde1a543448ae095db217419688a895bf2174454833915be2bb445e8785119a2c8e34787ac95db2b7c3a78aed019a22f4464878111ba202c47085bb15fe1fc2584c3390f612b7e56f8b6b15d92b7e42e88a9067203342a48adf0f612bfe1dc8b1a95db230442e88a90672158c3d88ae7819a2b7e55f81d3164521ae45e87850d2a23321e2c06b078a212444a886a95b3071458f48b987761fc245ac6ef115b0ea43f048a38c121dd242ec8b511b22d1c42e830f0efa2274011802115b122761878b3e90bb22d446c8aff116a236457688b9019a22c458083d311c21e2c451889d07a20f3c03f82ad06360bf45a3885d062e22b40f188d115be2b9c581c78b0f312bee0e286930c121b5431e4adf88022dd242ec8b511b22bb445c80cd11622c041e98adf11c12146428889910b92bb645a88d9062a2e4256fcb4715af1e2c3ce44cd89961332540c32f1661291e1978afa90970abc1c682dc905b01ac416884a916b2d1c0668a47116a2a044588ad706062d9a56bcaed150322d458d8321165e23745408b6911722ca41e98b3c9503008400f88c901fa05ec0c28b39117122d63b287510046008456f88b9116a22c418382ca916b2b7c45c88a3113a007458d8abf055a0c8459788dd101623843e187c10f7e22d446288d507322b5c24e82df05ba06545398b030eea0c4453488ad026a030c0e08a80948f291c5a380cd16122cac5b64b7186ee0d2a595c3030046008459588b1060e22e440c8b2911ba22d43c182a116e52cae58d88c907722dc446e880b16552dc65b888bc96572cdc4704b09968e033458188b9161222c45958b938f1222f2595c327165222d41508aee9613291c0668b4716562c0c45c832701d62c225a0c4ff0b6e15ba595c8c91682061445c881910260c9c46e88e116521e4c2dd88b517262cac4584b9380462ade3c18ab6969b1dc435d4b2b902623845808b0b87721fc2523c8c1019a291c5954ae191a22b844664a478abe291c45c83030f6203ac34486a1115a0c2c58588b0948f228c44e801d060e0c4445888ad16362afc0ef81db148e150c2a084e302ee01fa595cb47169a232445e8b93117200940108519004600842c8859d11ba1f8c1b683a316552d365a3802500422e4445c881911922d3446e4b818f222e025cac3210f612e4e010801f030a03f25c8cb471607008400f8b0301f92e3e1cc87e4971b04d41b54b8b8dd2018a5c4c6750f352e1e1d187e2970b16d45c1c78b0fe12e0638087ec96ff0e041fb4b7d8b761fd2576c8b10eca008c3a88aec95c300940118ae096f71bb43a64ae791460074337867115ce23341cf83a107fa13c403186e90e992de63768b4e96ef0f4c5804b7595ce1e625b9c37705992dc63c08b2096db2da45b688b896df17dc3284b6d860603ac58488b116cf0c2c5b34b6b964222f2584c2ad157e2c6c1e787ad0d422c2434488d09613227400e864516112da6181831116cf22b45b2c6a10f592d8e2dd87f096530f1c5944b6183c6199a538c2b514e12d7e2ec8b5d8e4220025adc45d0cc92b9e337867115cd2d66140807e96af16542f64b558d061eaa5a9c3210f5d133626687ec9647008c00f8b2296a316d43f64b4f8dde018a5a6c8bd0b3a1462591c66f0d422c8a5a5c36d07ed2d2634d87aa8ca71be43294b479192156445e4b458b6a1fc25a1c6a115d52d06010801f01f914863f884d30fdd146628c87550a412cfe3be879c967b23843e188b496770ad41c9836496730c9c40c87ad003a0e8c1568abf05ba10640ca820704ae1a3c0e54b378b761e4c3f84b358eee1e72205c2b505f6102c1b24b3386da0b12598c29b082d2cbe3de87b7116a0f744704b2d87320d92595c2c511612ca615a82fa964f1e3c3ce4b258b8a1fc2591c1fb11592c86012802116392c7e34c863c963b13dc28e4b1b855a0c8417d4b1986e21f4258bc5cf093a163a58ac6f300c52c4e3458b11867a1eb2573cae711992c3e3868802961b118c2a34b0b864e227400e82ad157e2c041408b0983da00540ca82dd05c20e840634b078abe1eaa582c5b90fe12c0e0c288c896030ab418d82fa95ff1dec45e4afd8ba6151a57dc29b08312be624f858e95ef0a6c10f4af5874a018a579c2ad063a0bf256fc81310322b7a578c51d11792bbe0118aed80420b2a575c3370f612ba616588b095cf227400e81c505ba1dc415982b10c7e110400d4ae58ba2151a571c5950fa12b862fb862695bf23843db88dc95bb0ae415b801a95b70c9c3d642cf8f120b2a162c2c50eae0b3a56cc75f05952b5e451889d07b60f6403f4ad58e1a19aa569c80f0fbd2b4619387ae959f1b743f04acd8892149a565c333159320743d64ac788ba19a22e1c79509fe170c2268526958b0c6c5604ac38e1a1d2a560c3a308312afe156832105f92af64078abb8746) (ReplayFast.packedGroup 6 0x202c62d892d18ba1e245ed4c53927a152c0668c5298bb022c0448051114e035c19680c9022d316e066893d16a6255462cc54d18a713dc6294c5780aa01442b985ae98ab2554629c78f0a5131364928c4d021d31462a78c4a989f02a409c4c4d815a30d2625c78917b13126047808d0e0e1b5c3a44c4792a21a6c0f985f9187a1892620c6f70e8d3056362862497f313dc28b46298d3630544a88c4117f2202c4ac86c50c512fe660a81f312a217e45fc4c45811a02241958bbe982b19bc620861b10222b0c3d6894d0ce63052621c591186931062a4893912ba1e4c4a285bb12a21efc047808d186a16744ac881715d21d2a5fccbf90c4930fe19582fc987b1b145fc881712b10b4e16989250aca0b4c4928c3d0ac224f261ec95505a6249449c84f70f0a02b4085861b0a92023c046808911ca014c4538c3d0cde19dc3388c131252253410f8195039e030400d8457090210d428e4c3d8f1e30e630d8a32981f16743e642d3981e0b4c61c895898770cdc3d64c3992a225143dc8c370b3a24e261bc77f0f9930d627b851a8c5325442fc81f312b21dfc31242d38c3603ac1698051114e032c0638015002e028415986290ee930a627b876c8c5318643428ac285a70b4c614862918321f8a619c1e90cd930c60f48668985b023c0448c2c9833015402885ae8c5303ac038806d00aa014445380c7002e028404e84a30b1e17943148c18985f164428d4c2d8cde1202615c5930a3530a64ae8549185118a63bc8797181e03ac0f989510bf2189431486770ce210d4494894d17ea159a607c2d30a92254436186c512b229fc4ae8c0f1853205c40d8955126a1de4613c78b17a53096251858e982f0eec5824c0f85a61b0c4a886c50fc22562169c9510a920b4c4aa8c170d8a256461282db05ae304c6074c2585a625541b680ad03e6309260bc2d312aa0db405681f3182e3096496830f0589305e3bc89510bf20b6c16b8c130c49303e3bc83a3126a0c54607879e98270234044866f0cee088449442d386da03ac30d808f011a01444538c13182e1b0c40b874d0d06032c06382d3002a005c0508c238c321dd260bcc1d182d30861dd8b36983b1e1449c4c1786da304c075881703e625442fc8c170cde189260bc051114e305a60dc6f90c99305e06582d70f59304e4a88bff12b130062dd87ec97ff1dfc5ff47a589ee0fce2ce851a83e730044aa87a5182e06a46098929036624b40f98565124907ce49a8929184202b40d485490622307415680cd05ba0db417d83b918360c4407e81f307e530860d48c1f855a0b8260bcc0112aa305c190892c983b152407b8c1b830a251260cc55f12a9305e0d98c15865624a23d2cc0112aa1e9419e8333125206cc49647a59802255456481a9180225546098929036624b430d808d0116015402987a50832105c1d186f50d1230044aa87a5011e0234038806f0e920f4c3924c13811a022434e822098230c8415682dc97df02340448bee981b1de4603c78d181930062a48c01126a1de40d48c0f180e2534606c6710f31301e3bc8c07181a1e7a603c779011a02243378677180e24a2607c61b0f161e344ae894d181e1e843378ac2981f1e344a68c0d86060c4c494808d0112078c10b4c098df2193a601c31b083130060d48c03127a302449481b30cee3004496878b12ba2ddc06f892518170c5c3d04c09811a0224604878d129a078c191821698131de404680890f3219bc603c221180b0c0c3ce4c038ef20234044878f180224a43cc866f17be0882600c7790cee1e625ffc7b90d8a1f3a5fec2b10566006a5fdc683102e1eb25fcc08f011a1b0c3a64bf78f261e544ae894d0d062b0a412c89b10492fd604780890d1a11742404bf3830629be537806a9587023c046805500a61c345618bf18dea1d1a5f7c32b04412fb6046808b06122f3c49a4b1d816e2c725f5c78d0f3d295618482a106de2952561c08f011a20345614be989f22f9e2c98516906f20dc0274be5811a022c18183c7081d2f8e1b687d097c30ddc3e84bdf86062c9a5eec5490abe159449e8bdb924a2f6627b8bd7816e146a5eac3090f392f4e18a879c97a30c3c3ce4823886a1202410c82310412f3e1e98416979b02dc1644b178a0a2c5a5e5c75f0e9e2f2605b81b306160b2a5e3c5f9178b1b1431143b1884a12cc22343af876201741d74bc38bee17e450f870514492f061918bbf83c6087a57ac3a715e92ef60f3866897771c440f3866697730c8c17c4bb7954a1282597c465165d2ed628384630cca151c388870f01ce01fa5d9c55f13d52ec625f8446975f1c443a54bad80a6015404786f50e992e9e5d186f10de62e9a5d5c6070c7d2ea65d186ef0dda2e9e5418063174b0e9c3f14ba38fbe1f841d28a82974315042378546973f059c0b98414950716ac5414b9d89c213543a54b9b8e2613c43a54b9987a620125cbc3a305bd2e4e22d866497231dec5934b7586261e6a5b9c6850ccd2db60e981fa96d71f043f84b4f829a130c5a74b69853610425b3c4410c7d2d1e3be8309164d2cf60ed82fc96731f0c3f84b2f8e1e199257fc77d0f352bc6337879a95d31bdc3f64ae78a921e82570c1e905f92b7e2db85ec91c3235436288cc91530974031486b8cee1e6a011c8d910d6008c181875115c222a242ec3390f59008e43587650ea2008c0108ae911b2))) (q (q (ReplayFast.packedGroup 6 0x2f6c5f68bf7902e1eaa5edc08f0112229c02a8bdb0c22181c34d8bf7088e347c2404bf78d36254402a8071164630645ed876f14ba331c49887c70b22181c4a4895912a230f461b4bdb80aa2f6c5348c19114e01542c889390d363394561894917ee25743c28c47179e1dd42858447185a251453485bb127213dc2a48acc9a1f06141fb4a69927a346c4aa855f1a3625545f68c19127a1414591854114d2202c40282ef0f5d29a660c893d0a0a2c8c68d89550a7e11242a088a711ca25740728d0f0eea17d4534895114ba349c4a687ab0f221be4337864c9a4f346c4aa881717d9343e6878add0856163a692c6c50f99348e3db8c9a9a431a6c3d84d1b9a362fb268ecc0d1299346e60c893d0a0a2c8c68e85470a82346c2318add0eea347e32a865d1915346e68d895d128a24e43c58d1f18ee19bc6484d1f8ac2206c49a8d1b12ba24e43c58c4d1249347649c893d1a3625743c580df124a347440d8c4d126934764a289390aae1dec4ae878b158a1e7268dcb2317da203462f8cff128a24e44a68d198f1a324268bc0170146309268ac0df1249341e3bb8d069a271efc3f746b78d6e0da2688c6b706d5343603680511a192b7645388e515b9343e0368051056a343615c81369a17181c6684d098e2e2002683c5491a0b1e343cc4d03914e23945fe87749a030cec2074cff901a33f6386880099f7023c04686f70df21d2436b895099f319c43bc879a98ef023c046806f00e2322c63b874c9967023404583b9196533de047808d0dee1d2464486d719eb253437c895096d716e45b54cf3811e023436186c50e8e1c144a8440188020b72678c3b905f133be15788a299db13fc2db85510a4d33ae179877499d30abc3ba4ce785661dd2672c6e7011e023440b868f0e99338e3c58ce18b721fb266fc607038a1a0431f4cdd87761fba560c08d01160ccc560450f802a00642874cdb8bf21892423c84700d533661dc87f699af19ec31d4ac5862a0c3c49a8ac5125933563738a7e98bf023c046866f18bd334e27f852899a30ab43ba4ccf8df21fb2666c5490a51332e4078b98999313fc2db8528998f005c09a8c24998b0e043c187d499871c1c4044cc18aae1e721b0c773093e29ac1b0858e997f18ec32c8432997b1ee43e84cbb8f761f4265cc549196f1a543d54cb59026023404583d319670c9c20b4cb18f7a2f8258cc7bd163132be34d874a995b1ef4655c3770fa532a64a887070e91329e3bb8ca58aaa2c9a651c1b303f532861578364993f023c044866f090d32761e3893099370e0464cc7830fa1325e045808901be0cb408a4c95856e1dd2649c3b91005323e1f685ec97a715745e94c8d8ce21e6a638cc6d0ee92f7e3c381b315652c8e02a805116462f7c2e885ae97bf2fb459189390b6a0154028895d128a16bc2bb8bdf191a323c3378c711923155c5554c8f8dae023c0468c8b0dee1d343ed87ed0fea1f0c1dc8a8f12612f7e4ae8c8d0a0a2f7c4a84c8d811e02343c5879112aa253440b86830f561eb43a68c450ac60c843738929124a24b45e5894897bf25743df86a30fda1bdc37c894d19122f7c4aa4c8b811e02343a587d70e8d3226047808d102e321e341874a97bf0234044877b0aae1e643ce866f06062f7c4a486710cee25345df892897bf023c046807100de1b9c3a6874710361c9449a860706122f7c3ba4c858f7e1fb2641c08f01121174344855f090932062af87b098ff15646354c7d816e0b2a63dc78518f306cc1634c778dae1c9263ac08b011231ce06f83250229315e3bd8c5698d3183c35c4c578ab61e7a62ac0df022931363bd855b17a52b16046808b15892fb602a8bdb80a216ca591c07100da179402a80510b6624e449e894517b62c8c62682ad12aa1dec2a5892d168e2c9c49a8303101e2fb2626c591179f24e45e78bdf855a24b25e7c78917b92c8e49c8bcf0ef61e243c28955125a2524405832116452f3e62b877500da01c42ef857717b616d42c8808d011623944538c4d101e31545ef860b0c1a006c6348567179e041e0858107015531a6193880f011a022c5e74bdf98d22f7c638c69b12a92f7e49c893d128a152c4078bdb0f2e159c6248949127a203c045808905a631c45ef810c98e302340458107179d31b600a80170c3131563ba8939127a25142a584f71512181c52e894905a602ac0668ac30d363152626c935189a2554636894498df10d428b4c6d927224f42a58565124a31ae0c285ec98d3023c0448c6518cf10bc214848098cb023c044807111ca01544538467088e1202631c80b0cde19cc3d6892918920d0419b8629124a02dc4964c4d926a24e449e89450a960234044878f168e2c9c555892d06060c4c33789290442087c0e281e31899297647288a70c222972630c08b01120c0c18a81151249317e3a5874d0e1a1b9c626c94d0ce225225edcc61127224f462689550a9a1dec5ed807100da179462f8935164e02340458303179d317e2a6878f0ef6022c0448c5e98c324e449e8c4d12aa15343c7877b17b6022c044807100da015402885e50b66203c49a8c5f97a62494602811498bb06cc1654c4d97b624f42c8807100da015402889450bca16cc4058c4d16a624b2626c9390a96022c0448789189a316e3c48c538a962f625edc93d127216d42c8807100da015402889450bca16cc2a58c5312aa) (ReplayFast.packedGroup 6 0x6a42ac8e5003501d603a801a80e701cc00d403d807a006a01dc03b003500de01b801a80ef01dc00d40398072006a027c86d009d001e4368006906b21b441a406b912a01aa415c8951055213644a888c9053225c4144849912e2152420c897109920ce44b883285572264155483d91322182302c8890c090aae43282aa80d72124035404f9082013a41dc83b009d20ae41e804e800f20ac00348299052001a556c617155932fe3088cbe976b004c5da4dbf8f021e925a7c08b169d31c60538c709a2f143468b4c57861e315a663c50d198d2ea640d8ba8953b1ee454e40b38f0602ca6d8c7831b61366e3048dbe954f1e4c5534bad811a2eb2205c3dd0815194e2ff86529b231e2c3cd4d678682366a6b0c03d1ac1354615b8d6699630d046c84c5f864a35425efc78319612cb61578b2c977b19cc5ef4bbb901a317a5a3c61317752aa63098bbc88a315445a3428b810a0a2a0c3c60f155102f604181868043008405e40d580620352069c03101a5113e01a844e887b00d4228403f804a10f200fc01f007d13b604384ec8083007c02040bb804202ea6fac7b714a137ce34a8c809b2f09446cb4ac190322b0264bc563192d31264068c48988b1a2c6224bb1805a2ec2233c03d08cd031e01480c6819300a4064429d811a0a720c9c08b0325011601b8044831f022c0c74a9b807a2a6a074c03901d1032e01480ca83a300ac0e84191811606420f6c03b03d9111e0168446839f00ac0e741cb8056072a0e6c02b0399072601581c882cb022c0b24d9980523662692c4b31a490ec601683b09be30ad46b54def830a0c1c1fb4ded82a616cc6f5c061076d37a602181149bcf12742c34de587721fba6f1c4650cd937865bc87e09bbf1b5c3f04ddd893a1ae26edc4e709b21d2a6ecc74509b61d326ebc3b91b95375624e860f0e321ae26e9cb3713ad2d961e38b649ba312742744dcf8a8e275a6e6c7b71545372e3db87ee9b9305342d74dc78086045a6e2c5c50fd936be2ae889c9137070c31e48458282104a41cc7b71b621bf40358845113620e46d786cd0d96013a6e1c4410865370622286429b7f1b7c35c84b30c7536f60b883649b7713fc4eb4b4f8fc22d3c3f14db98db21b6c0314db784620d8a421c84300d536d612a823c9b6716d427585f09b63168c1c487d09b5f1f3c3e68389070e168402748878b821fc2059c0b307120b2241fc04f110e20fa6d6c5c51b5713fc2934da98b2a27626d3c745097a1d2a6d2c16b082d368e34b87b09b431edc3e74825904a001a43ac88710e92d365a6836290e7225c4394d9f846e0d8a438c883113621c26cec3930fc1366e35085650f65366604e81430191365e0cb81ce9b2b010c0864d93833e06741b14d918086159408a4d8f8f7616543e64d8d86da1f3a6c5c5650f61362613d836a9b0f08e41b14d85855e0d8a6c1c6a10f613606220863a9aff17444044d058a0a1dd20b2c1650282063a5b2c3231a0a278c40e8b649afb1a5c3d64d7b8d4232026bcc6a10f6534161918b290f2e341451a80df12ce15744ed4d7389fe2762682c3231ae60ad417c81e313be1e340ed81df165223f449c88bf1a0a19bc33889dd1096266444e896701ae010c6a8801b00fe114c2208d7789e212026bac4530882120a425c323109535ce3bc877d13ba2664425c1c5109535c60318d6f888a18ea6b6c36b06c6051453d4b8b8dd62e2a638c0a918e121e644c88789ad7078c17c4d6994461e4c4f74d6783d20c026b2c58704c2051455280629ac7116c3344c318c2630c2627c2b50eea0d8c1b483db189d35861ed8a9a9abf09fc11e4d5d8eb21e726adc78b0ef62f4a6acc05f00c20eb26abc17707cd35562a58bf899f31e3467c4d5385c20b740a780c69aa30f4406d82fa9a9f17fc3b64d4d93760dc44e74d4b805a18fa6a4c5ff0c9d351e34e8c3a9a8b06e431e4d43902234fa5acc03b16b1350638a83df100534fe2af8b489a7b1a3c3214d3b84b20eb269cc7890f0e277269bc4bb0fbd34d61f285db100934ce48c807e9a6305cc2a34d2f89fe1db2696c5890b1610c42514d2b8bee17e450e48439132210a694c2a10ed9349621284a2991700a40a78b78990b16dc5ee4bed8a9a2aaa591cbed14d30d844aa8a690f1e2c8c4a28d25129a34a43378cff1916257437b87050b7632144a84d2986c225544a28a691272349e3c78c9090af01ac0698849112a215a692c36114d2148c4aa8a35181a252263bc2a1058d2fde1ee830097bb1e54293436197da24e41b0894d14d2339440b89490f0a2fdc6248bdd18c7318c6234bf797da205c1b0869b18ed2f765f6869b17ed2f6e40887aa979f1ee46924aa78f6e3002539c7b70f990d865ed8b2317da0d844058d0886c32f6c60c860f17da0d843b988a711ca29cc2bc857b179e24c4286894514d2148c036895d0f2616ec3e187f1077207a45534bcf84721afc3ee836886c330645f68d270d122f6c3078b230b221dd45ee849f0b1e34341b087d7179e1eaa5eec94912721e144538055088e2ff4496808f01122f742434bfd914e23945fe4d279a4e1a245ed860f1832014445388e500aa24e42d987890dba24b431d863d037e11045398d029a4f2f6c34489450c1e29a42c88d1b12b21b7449c8d1f8c7613dc2a58c6e9a37014402a8c3d8f9616ca5edc68917b530de15a877497b7)) (q (ReplayFast.packedGroup 6 0x164c28d80b712d2395e2b28dc9865a1eba428c851130a2674479c91507a6271a428c85111e6164c27b85290bda146c07689610aca2cec3d748f38f2e001a428c4f7141e267c53082a10eda17dc2fc8e64827b393c42880ef027a1fc473348519c9e270472887f0827b393c077813d0fe2279a09ec0ef1c9e04f43f889f6827b03bc09e87f1140904f609e87f1143504f609e854b130e21444cf413d827a1fc44d5413d8f2e1fc40038a108047395c4028e4f004627044d889af136a152c3c989b309f239442c9892f11e6149c29485eb0bda1fc43f684c902b209c4035885b0ade047e0ac8099027a047a011c0231ce239cc6e489ab0f26266a739c9e70f26275a6e4cdc90a9239cc4fb879116aa35a2739c7930a962842738ca050f2627a2731ca1b0f2627b26e4c75d1b9227dc4f587910b2635a428d80b71a5225a26e4c7930f2a28445118593186a02dc4bc8d298d12221619687ac804703bc7278023135626744cc899f1336152c27c85930a5217b43f880cd02f60eec694899681df1f0c3e48a048047393c07789dd1302276c4eb89e5122a270c01185490aa617ec4b3411d8fbe1f8c1d38a5a8047276427f88bf1272008a077ce4f023a26245038a1b13da03bc4fd4879807e21bc43c88210c0210f2077c54b09fe164c4a3890b0a5217b43f880cd02f605641e083bb139639841938417061603bc3d682ff051219bc0e981fc823b393c442811d1326261c4c1854b0b2613e429485ed0fe203340bd83bb12fe34a619384170f5a0bfc17d82750d12231e15b81ec823b04742a4885113d624542ac89c50bf625a2428c5490a9e152c4b68915139217ee19f87ae823b13e47278797118e001c50788cb128a24544e480238a4e14a422480cd064e0bec3b88773056e0ae46fb802315ea1f8c6e4841280472a9421984c1097e1f7a003c4f90b26149c29485eb0046001a08dc1590236047405e885101a5001e2648d290bfa17ec2fb8035186a02c40034d2989f234a2003c43d000e21f2463c1b313ee24ec47f89eb122a164c4e287f107860f041938e62910b393c50289f9130a280c4f4888506060c2c460896a910b24544e384f70366152c4a088c7127e240c29385290fe21fb406683c307821344193882d0f5a0bfc442866f03a607e41448417082205ec57a85f1094a13b272bc8051cad39be4cf8e6d933a16dc4cd4e6b93b627642db89d69ccb282438b8a0a9caf28d47278e671ca2395c4f18a0d131e285c50089f3134e26f448a89d1054206cc4a989171cca0c0c1928c7d12e9395e733878b1c9e28d46028e569cd3239c491896d1cc225aa733ca2d142227dc71e8d2713cd395e51a8e511cae278c506898f122e254c50b8a01137a27cc4d3891513a239963c989150b2606cc3f883c30782398e72f830b1cc313e42c985eb0bda1334035885f017a04f42b74e5f8bda05ec2098e5b86da31da72bce511cae2b5c72d8987132226044c28e5d8b2622bc494878b0fda1bdc3cc866f0bd617b4275817b0e86104c1d38b789cb71e2c1868999133e268472cc6771921395e56b8e559caa0c4c184897a9cab25fc18689969ca70c343ce491586de2452728c7c30f8226ca727ce4f1ca227e42e289ea9ca316e42dd89e89c9f28444fb85b71409393611586bc9c9728342ca8a009c9317642ed80129c8f136427184849c8b389c21785429c8708e46b64e41981a27ba71fc47708f61d1a71eca1b0cee264a71dc16b031d38e613f8283034d38de0f3866c9c6b285c5ff8a249c6708e46dc86ba9c6336e435c4e2f80fa137c3608909047538b634286649c571ef43dc89ba9c53138c26f84329c4f00f401c85429c4b138c2334e238f761ee44ff4c098bfe1e446044e1d9c3a388651486c51435387e0b881369c3b28a470c8a1a85a70b4c4a44bc59a562f1270dc899111238662fc86229a9700ac6a54e1780f2179270ac02b00520b82709c6170bc30ac43ba45dd8bc201ec2ee4e1180ee01cc2f24e0f8e5e1cd435c4e0d8f7a1edc4e04dff82ea03a26fdcdff1bf5382e30886649c130b7c17282b10395381e503855d12dd37fe6ff89eb0aaa25b2702c0e505f5380e3dd87bd1365380612786ba9bff15442ae89689bfb21842ca88e89bf728344f9855312e937e64cf899b0aa2269a6fbc03900760bfa6dfc05f026d365e015802905c9364601e803b0cd92ed6472819d05f124160cb890496770cb44b04ab38c121aec31e81a3120924860d98ab6923b0b8416f825d0395246634487b0922b0a84488c30518f1243624f843292131ae412a86c0920b09440e441b183622aca480c611176923e62a58dbe8ca71e4432948f58eee364200dc8c3003523c645f88f891db22ec47a48df91be23c2474c8cb11d9239646d88e891af238c472489991ae226244bc8b3112d22564558894911b234c4464889919e2222436c8af10d9219645b886490c3231c43048fd878e2cea03fc8a700fd21564538854806f009c01b48a18056365a022c0270089007e040801e80830204020401f805e007a020c02f008101fe450807e8027004c03f4011802201fa007c00f00fd006e480801a91f323f400d48f591f2006a478c91d003523b6484801a91d3246400d48e59242006a44cc9150035225e478801a912b23a400d488d9222006a444c90d003521b6476801a90cb23d400d4861920a) (ReplayFast.packedGroup 6 0x267c4ce85b90fe20eec4cb83270ad7157c3d74513800e2164507856b141a276c4c3830d0a2616d43ce85490ab625b443cc9870f3619d4504845d01be1512289c0ef13b627e44c38e97140e144c18684f914220a8443c82cb059206a41b68acf1416333c5048af1175610d428f487981de276c4c3830d142202b405b896d0f3a15243f883b90776272419280df05fe0bec0898773056e0ae473480368a27261c1508591061a1e7428982c90dce21e25d9c7050cc915ae42c89db13f2261c5078a11000e03bc6028bb31d1a281c74f896d016e32e427c851b05420b241ba85c90b8e165c2b589431192241c15082cb059206bc1b68827159e292450583c1044a0d3a746c9870366301415082cb122a02dc4e485fb12d93016181830b0f5e158c4b64bb39766281c3478e8c9767261c48a89c90a460c9c5d987ae90b3001c42c899313ce28146028767145930164f3859309f23a7c5eb897890b3001c0778c051d462162752c59f0b36209a751cc05061a33047514767861a3302288c7670a22189a751cc05061a27946a7c79b0cde19dc33a89dd13be181c22e86e70cd218ec31e8441032a23c42848bc985721dd242cc0ef10b227945018a2b0b721fc41dd8e5f13a617ec4bb485981de21642dc85c10b7e27644628903127e28045e489fb1a9e29244218e9f12d63a8c5eb80b70616167c2cd883706e606bc1624ea38b7213ec27e8903118a20940d58c169a9f0f043f786f70dfe353c4ff4ea1819a03da60bc2a1182d2f262dc82a1179225ac74fc5631b91305e1858c7c90b30a8407787f10fda0eec37b8c1713b228044e3832710b21ebc4ff85631a9e25ac5e489fa982f03bc3f883bb07820f0c1dc8c1713c6236c48b895313a2397c4ba80df064a0bec17f8773056e0ae401d8e690a923982734c5430a82118c22f85e300f207b260bc0ef0fe20eec1e083c3182e397c09e85490ac639a272fc59309f22f5a60bc7ed0dee1fc41dd8939117e270c56d83270f5e15242b189670616305c4f0811d0b22397c6a789dc9cbf1fc41dc81b31cbd305e37c8c169d3b13ec27e88208bf7158c2fd4c178d06277a602c9911302261460b8c05131d3a6e3038e5d8cf62d6a602c5b90fe20eec4bf83b90aae301472e4e9981be044260bc9851302164c27c8c1712fe3a643d7833f12be2f5e2ac8bd69d3315242b1851b016e257a74bc30d10d53a5645c897e9297252c4878a6e9d27061407d4e8f861a1e6a745c0df0a813a1e0eb81d5149539f631f863b04be072273bc3251ceb037c17d487986da1f9a003c0ef1c9e001c43c89e5141e26a44fa8991145e152c3f883bb13a639c47298a2a9ce31a5456d487990f228d47388a2d1326394c4d54e7190f228d473b8879146a393c0778e7d1d0e39c44d287f10fda0eec37b86f9132e268c37387450c0e3a2a738c0ef1c9e21e451a8e7d1d0e39d47388987141a0c3451d4e7181de39c4667898d144a0c345934e7181de1fc43f683bb0dee39c474785930dce1d0c748c4eb0bd53a3e30389c30dce1d14745c6670c7a0a640f481c89cfb19bc3f68e7d0dee333c6a78e898f32289273ec66f0cfe1e6450f4d4f8c121b7435c87df0fc22a94742487981de21e44fb89e7140a26ac27b82a10d2a3a1c5148d4f13ee279c27b8a110b26152c51187ad1cfa2f644bc4e7d86060cfc4ea836f0a2e3a2c63b48799c9e03bc73e86951d0e27c43f888790776271273ec6951d0e393c0778e7d0a922d54744854b1416333c5044e8993be333c4f04e7d9d0e393c0778e891cfa3a363f883bb15b62722744ce8913fd3a2e21a81a917553a263f888590776271a73ece871c9e03bc73e8ccf15b630844e74e878c121b743ef87e10c7612fc742c1530b5d39f672780ef1cfa1fc41dd8adb13993a0e27b85269d031a3c31e4e7f867e1ed273ec4ff0a4e11245748e7b8c0e19f43324e6f9caa1e72735c66f16053996303863a800f17741a2800692830f0c1e08a6e91e71dc417d48798fda1be4193815913dd21663f686f9064e27f40acc6830f5904f63d78327065a259208fc087010617c208dc5f90ed9008e52d8af50fc1001e01183b9027a001c4da89af12fa26544d8854b0236394c4de411b9366046c3e28aed1375046e4d989b5136216dc4d7854b09f2164c29485ed02b226bc4d984f9136a164c28d856f016e02c408f88591092034a003c0071cd6214408d8a351cde39d443c85b713e6394c4c14851940e27b42db89fa823739bc428811b1cca27a208dc11b0b6e23cc4c2411b930e24541e989c8800f001c3e487c713b227e44c2899d140627a44ff854b02362984142871d07ca10864a08013001e00444304007884228d40038a171312394c4d04007946a001c4c089991cf3394c4f14007800e39de4f989831ca6266a003c879000e25ec72c89a6800f001c73ac9850237394c500400789ee164c003898f0bda114444e8529023615ba003ce53000d39c650f8e53131521e64c38a0d1ca6267a210c42110f2399e4ee8a070a9627b243cc54910a226044ed89d71332154c4b387af067e24544e148518a9221444f585590f5e0cb44b448518a92152c2a78dc912d9108642889dd140e26844f689fb09ee0a84293876d0b2617ac48588cd0842132428d85170162129c43c485190a226044cc891507a6270a428c85113d2266c732c9eb09f2)))) (q (q (ReplayFast.packedGroup 6 0x13442934edf8b962e0272cce5919ee261a76ec5b50b76396c4c14e5999ee28341868b3511ea378651d855b0cea14144b68ec9141133de2ce8bde8fd70c9467b44378b7e1faa09ec843027a292208ec5571669001e003811d135626644d487c3133e25ec21b89a71cb2378476f8edd132d37863e187f1125a22cc2da85bb1336141465c85ab1dbe265c74f8961030a24b445983f706da378276fc92d11662ea276ec31112c23a7c59b899a9db71f8c3f086f31505396649688b307762ea44cb44379352267c4bd85571cb210da737c18512c121e63428b5a886f24b445989a1174e39ba09ec837086e209208ec007023a283c4ed8987054204f44e4836f060a21e448a82c9140e02dc75f896c9db3181c3048a09182f1be45054879930e04f44e48305147628443e18987027a27241dd87f10b6a0dbc1508305141a0b2405b896d0f3a09be2a48878827b25144658ba8823b04741378991145e04f44bb8c1713a63b5e1dd8eca982f3b3c60b8a2a9dab3a945eb8eaf89f613f44124c179d5e305a769c4350c7d3b46304863c9d9f156444e4ecd833a08ea09ec991027a0c345158303118104f63e18cc1145604f44e983bb1d3e2cdc4fa413d93223304515813d1d5f06cc7388a18827b31dc4c88cc1027a28aa621c7c3166d2e8e0668528827b0db43e185fb13ea16ec3f8833f07d203ac1dc841108260a2409e8adb020619bc17f81d303f109be08e800704de1f0c3e38a2913262e8c51688e312ba008c4ea8eaf159e1b7430486950fbe18f412e8a8297471f0c3b3899284df09bc4c98767145a310c182830b17462752765c36f1bdd3afe2b28cb69d5f245450d4cdb89ee27da621c9930542310c4bc80b719b62754694c36f0591336e4ae88e3174e317450d4c4393261d9c72b8a2c9747264c4ae88e3174e3afc5d18a1b0d86296c0d98d2919b628a2161c2b70572235a137c2c3188609bc4c78eaf1ca93b2606f8ebc9d8f16ec756426f98860b0c186830504de2742760c5051d7207a42a385cf1d513af62b08ebb88ba150a759c5b50b763aca75cc1e908ca3aa267bc8db0a9228d428280df19ed310e1618c43198209ba75ac081010a07fa67bc2fb0a860adc15c84551bed09be4aa88db175109a6134826f03f1310e1618cf7188510de27d84370a2d33de1618cf70b7616d41dd836f1bde3ad475bc549146a155c2828e8b12e93ad61dd836f1bde3ad43ce89749d6b1e74759c9f31cb714146b2c0df0ac2150267bc7f10776310e66089d08fd713342f542c38fd633dc182830b1cb63acc62185bb192e3aec75c82c31d6e2e8a621ceb50fd63acc18583050586310c75b8ec098871f843ef83a51aca2a0a161c30b060a06cc1618ec11d721f7c2a58c429d670c2c1828eb30fda16ec64b8eb903663ada64bc925192e24f275cceb902793ade3618ebf1a5218946b28a5b1a561a2456d4d659aca22aa759c7e10fbe0e941b08a830012002c00688ab0bf6300400d4e5b92ca35962b2813c99ef1fac75b8eb31aca396c2dd8cf705422ea446185fb18fa22aa72dce5b1d6b32cc3f84e5b9d6a396c3f14eb59d7a1fc41dc85910fba3ad42a5832708263b160bd85ec9d6b1fc41dc83e91d69359675b83451d8a1fac7598d651d793b0e2af8b549acb31dc1b6836f1aca1f8a75ece5b0fc13ace0d481b31d663b043f087df074a0d84541802d1a7a233a759c1b3068a3b0c2da85bb1d8a3af47594ec580a2014c1b083ad0fc53af63738ebd13da141465c85ab16f13ace1a287e10fbe35642d583ad0b7616d43f082590fbe16ac1b0836d03661bdc1508345059202dc759868f0e893ace02c89ed1d6625ba761c2a10fe20eec4e58ec30f5a0cb44b286e70fc20db45e64ec38d1e272a760cebd19ee2ea275ec6e7119d3ade3f685bb1d821fbc1dc83bb1d6e32cc1508ebd1d6b0a8463b82cb06da02dc3f183270822096c54188c31d6a22aa75bc7ef07760a844e28c7d1d6d3b063f685bb0b6a1fac15081b30fde0ee47608cb3064e2b6c3d78ebd1d861f8c1b68bcd1d733ae45d388c30ac622aa761c7dd0e6e1042760c7ef07760a8445d8935139627142828cb915061bcc3f0836d179a3ada75fc5ab17493af63f087df06da0e941b082c9150602dc75dc8c30bf622aa75cc96f0bf627b21b9c373035e31da75bc9651d6b158c09e4d298ce62ea44558d2911a53a562af84869acb16ac45d8b788c0713ec301876c8fd724a44578e950b6a16ec4c1850519722a0c2d585a9068a359437b87eb1d5e25fc1b78eb31bde257a759c5050ac6150429f80dd01b204dc2c784dd0856128c7138a5b1d63185c11786ba9acb24a44578e950b6a16ec4c1850519722a0c2d48cdd12fe2bd43f0825b0fde0ee46b24e959d2a3abe457892917513ab627b85289cd302e4164411d823a1f0c4f3411d800e39a408e89e49d5705ac20a4ea98026003c01d4ea78c0e1b5474b4ea38c0e3a5e33d863c823b279c4f18981061a04742dd8d4f13ad3a360d98c769cd3001c4f289e7130204742dd8d3f13ad3596193841099731f8c3ef8d650b11047645f8939023a27745d388b91385047645f8939122a2ea44e14023823a16a42d5802290b3296c3f0451389be3492003c0ef000e144c4d5899912f6267c4d48859134e39644d08c910cde19d44d1860708ba1b9c618863d180b1f8412e81c890b3) (q (ReplayFast.packedGroup 6 0x7f605e800700023b3c67b81fd167216ec2da815f107d07f63e1837705421fc4759830b1cf21f0c6d888bd11f607f2767c3bb103a33dc4e14eb386162f3241fc83f13b139e649b859d0ab231da730c5010a4d396608981150292064205ec0070002205c40e89d307763b2c4bb8de10b7202f45014de187762ce26e9c32d1b53159448c4d7185720adc4764d4f8a0a293e2af8a4e817b16d42dd8ee313e9025e05e8586800f001c04b89e319ee283241cc6d50c75025e0038097130e0c3441c8de113b5025e0038097061a2f4667b8980812f001c04b811d1301025e003811d02be025c4ec4bc98c82241435f4a378a1a2f2242fc30d1ca6155c6a78a348fd719ec30386e70c791d9e51285f9142d0f0615b83738c2e1dd21a3c171015502f60b8858c80d702f4035885e84df079417c40078f8600040038a0f141a09bc3f883bb10362722137c98713b609bc2ad8e5284df16d44c383471c9e394c4c3896d061a09ba1a3c96d0b6a261c4ed8e530a9222c451b40078f86000400383470fe20f0c1e083bb06e6249c4758985131e26042ab8bd11cc10d1e2dc898513b21d9c50040078f8600041a380070fe20eec1b98eb31321179e36e87e486e71f0c3f883bb1cb21f0c3f883bb0ece374a003c5e7000e263c76e889d12bd001e2f387eb1cf20c2c2f385e9016e001c04080fc800f3b3c5158da91d9e245c46c830b0b7e001c1b98ea48fd7179c3f5434780020d1c6b88ee10f861fc41dd8ecf1ba535c66b8898f1d9e26026b8cd711dc336bc4f14d718ab231dc6b88ecf145636a67658da89ae302dc18585bf05423b3c46c8917000e2f5c77082ca868f1f0c0008347132235c43f883bb1d67206c4bf4d719dba257a1a3c7c3000235c43f883bb068e39664f2881b13850d1e3e187f107760ee41a387c30fe20eec7298dd3945636a640d89d09ae316ec6b889e513c6275c1868d4e9ae316d475b87ea98ef021c04185f29163141474547eb9ca63acc4ba43478aae27443f58974800f0f0c1e08a488003000400383451c1a26ac1a3899883631b440d845fb87762bba1a3c5fb133a13e44cf85b90b3a1fc43e883470add17ee4cf88b1134e17ec63b87f0916322c4181899f12f6395418b8d7112c2267c59b87f1133616d472d4d71877225842ce87d10f9a0db43618413082206342ab892d11661e6433786770cea26844d18607053235c2577c3711a1d22c64cf8aef134e17ec45887f0956724b400780130022225a458c99f15de269c2ce87d106f60de43e685fb0fde267c2dd899b0a0a16fc2e086c3125623bc45886f71b52292441386cf0d9626844d2868f0c122acc3ba4c77933e16ec4cd85bf0b82167458c89970f9a1f441bd8379125623bc4588c77104e29243f78da98dee1c0c37f89a3134a183c3418b5a8bf70eec4cb832707820f0c1dc859d125623bc45887d10f9a0db41bc837b082605ec2fd855918ee209c52485bf0bd931de3678e71134117ee1dd89970b3a25842fd899b0b76152c2f64aef823a267a427c55113ed1ece2ce8da88003000400387b3107320e44fc483d9db218f241cc9db0b322f7a3d9c001000e33dc4ec815f8b2a2f7a000c15f0002279a113c5f70ce6189a000c15f13b6057c0038001044e2602354c013001e0d36008886c844f0d14706822684d700444724227812e089c182830b1386259c2fd8dd2844f23ec49b88bd1b621fc40fec5bf0b822f7c2d08373104e09ac524409793c60c343ce88f50aba28d433a89670a0a3b244ef400182be00044c040218d2218f2000c15f068a001c706802100020c2c1dd89c312ce17ec4eb85bb0776270c49b88bd11f60f041e1837717be36c43e785a10d86025c4138a49126e22f43f688390f65025e3688e7113b9024e37c8a1e8043001c1a28e0d02be000418689e280030eec00080930a92008456889328043000404983bb124200842a9809681f716445ef4093926e024a059c5bb023d024e1dd83b90ad200840498031005e00cc47b80fb064e05ec20b87ad051219bc0fe409386ee0a84059837318ee2bbc1e083c317be1684049834d15de02cc2d08837108616fc41e81ab1dce089a04bc9c313ba275c1938df2804315a41bb8c7703560a84164837315de0f041e18bdf1b621f3c2d08093106e20ac41e884f0042025c3b6834d0d52089a3d9c9c313c20c9c37b8b8113be183c34186650e8611bc3d9483f92ce3b8c4eb460581be044a000c3c107860a841bb8bdf1b62168449b8aef18ee0dcc1648921035620fc415884f1cb2179c4f1855d0042000c04b876d000223d433a86051dcf20e43f64e59966a278a281cc7706e606ac53240998a060264294409385420dcc164882b0126216c090415f800e057c67b8a108697056c2f6415f800e0d147068e5919ee3b9c3f882a106ee057c1a54ee79dce09ae3f782a106ee09ac1a44ee79dce261c48388c912863ba418289c906ee14844218bdf0f9e16942d388370da239c45034ee98a42210c5ef85a50b4e0dcc41b4ee7930e28341868de1941a261c47a8de10f393b9605c82cc9dc714142b18e8a9dc306ac75740b189fa02c428d4e59800e0f0c1e083bb1cb233dc4c389c91dc20c2c4b685fb13920ddc1a28e0d1ce2281c5ef85a50b4e27ac4a188c9120e1f3c36888371086272456d86831dbe2822770c9c9130e39c44908a0689a3) (ReplayFast.packedGroup 6 0x2cfc79388e300b60f4c40188050e2a1c4c3968da500fd016e59f8f2711c63c3c02d8f2c9e1f003400580090fae23943c688d307a62c3a02dc05700b61f7c78783d31996200c38a8f289e5b3c9c4718f2d167e002c004800d055a225c3eb88e500b2015c799830d115e0a6c15a83d3076a1042799cc5d001a002c00487d715722392793c00d001600243eb88e50f162cfc1568f27112d30f6013802b18793176006800b00121f5c4728771004e00ac3378d4b119e19dc62e4f27801a002c00487d711ca1df47938d970f393c9e006800b00121f5c472877d0052009c015830d061e22bc455829b0442085c33782f50f3215240894b3f801a002c00482ad112e22ec59f836f056a2192788c77d10d53c3e02b805b1e4e2a5259fc00b00120034156889711761f5c47283090efa0a7c59f8bcd11292cfe0058009001a0ab444b88bb167e238c79687d711ca0c243be80570052009c7978f3300363cdc0868f0f1e22064279bc53701ba2c1c4004f33801a002c00487d7164e2392797c0570052009c7974f2d801a002c00487d71e2723946cbc55711952cfe006800b00121f5c472878b1a1e22ac59f85490a9a181400d4b3f801a002c00487d711ca1e2c1848b3e98f316e44654c5d915e30f614d8220960f1c54389807e8faf3cc4006800b001230f446f88170fae317458342cf83660b3a62ec009001600343eb855f0d2a1a843d788cf10da06cc18188bf0f120a7c16580b7065a22aa61ec69b1879181601480270c0930f63eb8c3d0606320261ec7711a96233c3eb88bf0f120a7c006800b0012157c3d88c3d016e31744554c3d917e1e2414f800d0016002461e88bf0f120a7c19e88bb07020b2262ec33f068222ec436838118f130f662e886c914f1e2416447d791861dc402b802d0052009c006800b001200ac4658f130b2230f446f8f2d114e1ebc40c87d70fb622fc3208d97119e225c3c28c5311563cbe08b811302ce0642453cf2d1186232c004800b001a30f446f8f130b2222fc45388d30b221dc4006800b001236a434488951a961eb446787db0f0a365c6298896914f232c006800b001222fc2a488a70aca22547978695119e1e147994f358d361eb2796c8c30012002c0068c3d11be3c4c40b88cb117e13dc2c88771001a002c004832d112a3cb43d48d4b119e1e141568bd7112d3cce5ec8f31855a22ca797c8cb0a9613dc016802717ba112474884809e5b232c45f854b09ee229c0168027001a002c00487ab0d1222345ee84491d2211fa794cf2900fd3cae3b882e90f5219a2794c5d70b5d3c9e2ea85ae9e4b1a243334a3187ca01fa453c773001a002c00485b50b7616dc4718861101629844028285114e0f841ae8f2300fd229e530880b100a0a143b988a700b2015c02d83e500fe28c4791c4e10b1d30f6789805700b630f2790c3cd10262012789c8cb001a002c00488bf1e26237c2ce82ad056a225c5ef88b69e3f16743e84f1d8f023c6e2ce8b189e330e043ea4a65887610e45324f178f7a1f42789c8cb11863c4c47182b5116e1f0c78b8c2111753c5e45f800b0012003415688970f120ad445b88c31e26238c3c9881915b61a840034f158052009c0c580db02193c4e02c805710161f7c3f182ad056a0eb41e98adb0e4e200a788c16910093c3e0b5819091830ce44604f0d8eee0c5c5934f0b8da20e0c3ea4f098dc21b7c0314f0780be017437a4f058d36121a781c44b089a292a780c3a90756018a55ac7e10fbe0ea41d58ab491531f843ef863d02a622a2300c4f70a9e180277fc42308cd3bf61b2825306d53bee650836904fa36d277cc1c50c793bde3bf8381060a06cc77b409f8eea027c15d803c9def189477ac769058d3bce1ed80e89de31ef4777c35b13693bb64a28011001e23a22fec5fd05461db2678c1d319e12ece3078bb29dd70c8417c4ee1806a209c7704ee98f120ddc1644ee78bb21c844044ee58c22184c44c4ee1899e058c5244edd903a39c231ac6350c6e1312767c011002600e22e3c5c717013a361868e8c9d331c143334e7989f215ba72ec2990e91343e2ad889c99470c9474c4b15860e2f32111c22306910a2e01780331946242a133c6f1162907fe01a80310a5507ee0ff81fb04ce0a2a480c2a106ea3b922cbc5970a2d20f6186830513a1180605b851c8003000441e899f0c02240440e8997163216744cc45fb862217ea1bdc5a306f61f42137c2b704dd03b675680ed18692406300883d1356267c4808e790b76266c4d38d0f12f619dc33a89a11346181c72e86f71b9939e64808b389a1f269c4cf8c91133124064d3899f1a1e16d42dc85bb133a266c2828e79125a25ec3378675134611744808c310a8e039444b4d0f9a1e39e64d38799134e267c2ab89989a1f1f0c574897b134e19d44d186771342181c33783b911662d6c3338e2d1bf207a40f5845708b6364455982b901c20bec1818b348c0320f400089a9102e18025e8cde1132d180641e89a713520004300881b1ca9180641e89a7133e33044cc41d58c0207543274ab79caa1e6a42fc3bb1a1d20f6003883d142233dc4f3483d800e00045178817000e28bc4c98a1110be28b205ec4f90a2d001e0008007017a261c40b8a0f103a27243e183bb0fde0c141bb87cf0d86245455b8a0703521a3c41e41fd8aca2caa05ec0bd03fa2f426d8c30715dd))) (q (q (ReplayFast.packedGroup 6 0xa9415188208053002c004800d005223947b98f3700160024006802911ca016446788bf0f0a00ac1738f8a9ee73e24006800b001200a44728059119e22fc3c2802b005a009c278848108b23dca7c8cf3711c93e3e2e28528987b00340058009019a037c61e88949f1b061407b4f8b95ae238a7c4c00d0016002401488e51f0f00ac797c66f0f4100a64658029115615947974ea18b3a3552014c02911c6002c004800d1c2a225c45f88bb0056016c05b81851e2a3a8417d4f838b3a3e0a78ac3b907ba3b2c45b4029801600240068e15112e22fc45d805b1f0e1eb401488951e2a0bec17e86a10d1239c278ac185016e00ac75040299f0e1ebc45f8029004e181478a88c3021a03347634f87801a00240058f87102e237a7c3c00b0012003470a8897117e3dec45d4f839e921dac5eb4f7f87ba200a592c7c116493cde0158059119e016c3d08c0d0cee234c6b588ae9e2b016c02b8103032205a417d4c8580b23034467402b801a002c004802b11e1083627f8c8480570c0c006800b00123cdc46d8e15112e00ac44a830b060e22bc79f88ec805708344718f3711b60c0c006800b00123c541dc802b078e22dc46587c3166e006c302c5630c0900ae0058009001a0c0c70a889700ae00a401388bb060a22bc7c1802a9e2b0c0c02d82fb019a037c59fc8c31d8e232a106c00b001200341818f3711b6385444b820d11760c1445786a11efd00ae013802b0d3a0872106c3031e6e236c02d83d310260bec066820d1e2a037c4618f7d1d5a1e544698b3f10050836181805b07a60be417d8813001600240068e15112e015c44a830b115e3dfc106841702ce063a7c2c8130f5901fe273807e9f070bdc086816903213e0640c87ac9eff0c0c40887ac9efb16d44024ec78f263b1a70ac05b1c293dee2ce8d229e6f0c0c02c88cf004e00ac60688d31e6e22bc0f1868704393cde7bd8059119e003400580090cee0c4c55588ed0f163cda7bdc059119e3034469830300b6003400580091ad60bec4368677062e2aac455878f01be006a7bcc4f70a553dde2c38f7589ce1ae20aec71d0baa20220adc15b02ba1fc27b9ca3111853dc61bb87ce9edf202439788049edb0c947b4c0df165128c62a68b2685cf0f8c5184059805a00ac17388db00b21b9c69e4f458f220002738c28103d930f60c28f44960f040c0c7405980b2238c004800b001a237c17388db187a225c016802b1dba34f445d86c31be9016617388db00b200b401588111ce21a3c3d68bab06563da41f183e5053a01fc5838ddb15193cce401828303d930f602d802900560c8417042e785ce234c015802d0cfe2eaa434c1d306010b9e006800b001221a44368c3d1e661e341734f6b8ef623c27b4c05b0016200c4028b070e2a05d47b3c1ed0601365e40a8f66987b016c181830d1b2d21a6006800b001221a447683230d2630f27b3c3d310053cde1e988e290d3002c004800d1ece225c3be8869111a1e34184879d1e6e0ca444a855b11e13cde0058009001a3d9c44b877d10d222343c683090f3a1524016802700563cdc34982210e7a121a7b3c05b005200ac18e82e090d300b40158868899717cc26584ec9ecb0e641714f638f02166465d4f61902e2d527afc4f90b32146a7aec37d035e0b1a7adc23706d53d662ce8c9a967f1c8459f4f5784f61aea7aac2370d813d4e11b83df06d53d462cc8d229e9f08f41b44e698f120dfc7344f4d8d161ec27a5c7bb19353d261c0878317993d1e13f836a9e8b02dc07b42cf816e0b3a7a1c81d0d361ed27a0c7830f9d3cfe34e8c3c9e7b1bf44214f33805a00ac33786751e653cee13d823c9e73152459a4f37805a00ac34986428c3f1df428e82cb0c3e2ae25b4c81b16d121a63408baa8b7b1e2472f434b8b7a0d2a1c5c82b10d20e2a799cbab11a53cc62eb85869e5b13d43ba4f2787260d8a6fec05b005200ac1d182e29b2f38544594c8d879a20121e1c7c30786221a62ec77b18690d561aa823a967f1c8c03f47d783be0f3c17f42e7917e1dec3cd405b801a002c00487d711ca3c9c02d82e7167e237c40d88cb1176365c62e879c967f2cfc4654c5d801a002c00487d711ca0c247984b3f8f963234173805b1e4e003400580090fae239440f8d97167e1e641818c5c9b2f003400580090fae23942ab88f09a9708dc35d4c8d80b6205445d80090016003440688df11960b9c3eb88e5055a225c184811d11e10b9e02d800d001600243eb88e50eb21e2c3c6878f11c6234c00d880d102a0ab438688df1176225c17388090ba237f464d42e78012003400587d711ca1e3c00d878d11a61e2c47187730ffa0f8c1f282f30a8e119403f405b801a002c00487d711ca016c6468d4b0f16238c17388029a97323402d83031e4e003400580090fae23943b8879b167e19bc6a588cf117e19c42a688d310f2006a646c05b0606003400580090fae239464688e30f16365c59f4f298f863372646c05b06063c9c006800b00121f5c4728771005a00ac386888d0f1a3ca43208c8d119d3ca6006800900161c3444687d711ca1e3479387710e4e1cac6a588cf0ce21e7c01680270a92121a793c00d001600243eb88e50ee200b401587770ef2237c46786e70c81365e6cb88be9e1f1c1443c4b3f801a002c00487d711ca1dc43ce87a10ef219bc6a588ce80b7002c006800911e2) (ReplayFast.packedGroup 6 0x33944ac4b498c12181c5a4808f011a01bc038881710221a3c4ac895d0e4a1d1c4a286c31f6b16745394fb3826a1632654c08f011a1b0c3628ca898c73ecc4a68d43127a33944a4878518c53ece3868c889f63105c1e683b4993b0a8464e4b2380a6184c30382bf039e183c037823d164625241b6808d01123ec44ac87e30fca205c40d880d0e6a255449a895d0f160c24788892903c6086a7d8c77106da0e041bb893512620f1c1b14faf811a02240f18329043d3eb624284871f57108c2234fa9955624e27d3c4851dfe121a7d2c6df08861ae427284329f470f1c7d0814314ad3e8618d82de9f3f0a6c3a24f9d8d3a0cac3d64d85873236127cdc2fd1ce20bea7ccc7911a253e5e00b80c69f2b08e435f4f7d85c20b740a78f7c9f270abc16e8f91872a0e5c0314f878562183417082dd0c7a18fc0a784c11efb09840314f738c1a19027b3c50d0ba604c42c44f578986054c0314f3f87361f8279bc7e30fbe0e7457a4f3391c60eac3f14e319c62189a78ac68703c2199a0d8c77f03613c4e22b86689e13176c1eb88049e03203c77ac72307aa200a76dc81b1dab0a6c3a64ecf8eee1f44760c5e907ed3aa63338ea90cc93ae634287051766199c754c45703d200f2730c54b1c8539160528dfe912b24940088013001e2252721c1830b3e17b2719c77305f20bf40b980e89c631d4c77a4ab585c2028459f441d883a3982004c0091569389e0048f009c2b002476742678012099a708c0091e112166004885891530024454409f8012027a65cc009197137f60048eda804700240114df780123ae26e2c0091d5136e60048ec09b6700247194d918012390a03ac00900e935b60048e109aa700247184073801201ca01cc009007132160048df680ef002403b403b801200ea63cc0091c4d00f6004803c987b00246c84ba9801239125a7c009169d2e2e0048b8a974f00246b64b79801236e259fc0091aa52bd60048b7895ab00245d34aaf80122bd2541c009175129ee0048a8294b7002455740638012018a48ac00914f5238e0048a5a906302dc0c2801d005a03f476a88310081236e0a9814706cd234e3e08dc4919f12cc250435584a60d52465c145026d230e3ff8546917f094411d48bb801200ec01c831b055a0bf245bc3a3029a1f8a459c14d031d22be0a3813891570c0c3d048a5801200ec01c8abe8c0b0b7c1718337039509a62dd85ea80b3075c134864e80af1114240402b86460f1c6f84029801200ec01c829f05422fdc432401d835a0a8c165400d87a6002e19182fe80130074006800b001222dc78988b7003a232c006800b001215642a588ab00360cb4302401d80b2233c006800b001200ac014801d11560cb41948056913f183c38d8d4a803b00a40158059119e00340058009003a22cc190831d00ad0df638b8802803b0024006800b003a23c2173c16d01d106d63438b60803b01644678029005600340058009003a23b4193832300af239443680278cee1e8200ec0b700b2233c015802d005602dc013805700b2233c3c3801d0a39015e02c88cf03661e1c3b582ca803b00ac05b8059119e009c0d98787087610e41658059119e1e1c452801d0ed60b9c28d88370b3e232a013c059119e1e1c457800d00160024014832b11ca009c46981e300561e84518879d0cde006c3c5845d15aa238a013c02900b2233c006800b0012009c195889e805b0df40da82c4804f0034005800900b2233c44f8057118622dc27b88cb0f2a00340058009167e22ec0148321065a225c44a8185117e009c2ce85bb11be238c78a880b1ef9009e014802d004e149c2f8844909d611fc3d48480917f015c461800d0012002c014832d112a22dc190889711960164467878518a522de006800b001223c2430c5911935015e46580570a0a00340058009167e22ec014802b005a009c6fe8897190a236c1968895117e061461e855f0a8236cc78247af8f0e245202bc00d001600244368057116e2cfc45d886100b2233c3c387ae90c337f445947af80b22454467405780120034005886100ae0ee41ee88e30f821e4463c87f080b71e343ce40578012015c32287af027200340058dfd00b6225a6fec009001a002c0148059119e0c8444f405b801a002c004886d005200ac02c88cf00b606cc6fe832d112a22fc05b82c506da0d926fec059119e00340058009113d2cfe02c88cf005200340058009064e227e60688e48f5f016c005807901ce3d9a03fc0e7060100a6014800d0016002403f88e307a61ebc7c8800b00b60f4c17c88131f0a1a2479947af805201fc47187af11b61a844088b108f5f00a403f88e307a63cda03fc059119e01fc3bf80290056003400580090f5e3cfc44f47af801a002c00487af10d92b5e7ab81ec8f5f01fc0158059119e1ebc45b89211c2a22ca3d7c029078e2ca479b80cd11b63d0c2af8b3f117d01fe014802b00b2233c006800b0012237c6fe88970f0e01fc47187af1f02227e56b88e48f5f00a403f88e300b2233c0058009001a37f444b87871f0e236c34486a1103222343d787910abe1594000889f10ca3dcc594407f80b60f4c665807f02ea0bea03fc05b07a6332c40782f910060a0c03f4f8f84761aea7abc2831ead3e2e2098741081d3e2627f8f8e9ee7002c00480e900f21a0c0f6489f80b6002417c82fd07a203a2173c89f003a)) (q (ReplayFast.packedGroup 6 0xb4c291808f011201c432285650d363c1477f8484977f25145df854b12712efe4a28c970ab224e2169c9550ef21e2c5df82d312992fbe124824d07f50b4e33882d2977f25543c587790b0a1bdc23f82d283e707cc4a2447f80b619bc33b847e948319bc30d8053177e29044aa8fe7129a19cc494832b17de3f567ea81ce9fcf29046418954948319bc02d86770ce224a4520894c977f19bc04680891fce255433b86711252253418e8bbe9fcf19bc7f2c321190116162c2878b0f221e4c4aa894d190624f25bec5f70c9d16165be83bb12620ee415a805b0eea2514037806d00e2161449e8fe50a0a3f9a2c2c2b5128a016c037806d00e216ec55387ed12b21f043df842112a23f5c11c836b0b0a1b5c35f4f83860e3e0a7f3cce108412df64a28fe716f93fae7bd8ab29fd30ab47754fe580b601bc03680710f863f927f3c05b00de01b403887ef1e523f963e0893108423f8e2828c3685a725143cd87990a9215441694cf38d0633ca763c54b1d8d3f860ca81ca9fbf0c4c4354fdd80de01b403882b5055a24c45598787000133ee40b8cfa90d71de44354fdb88423f663ba8fd78a1a142c42a4fd5811a02241108195043d3f4e110821f032a073a7e8c5090ee93f3e36b87de96fb2df449e4fcd8eee1e627e5c315164d3f263f881610a513f1e2d387d09f8b1edc3f84117811602240288117022a026c0644fb9865a1ec2463c2fb118e0bfa79cc78117f1321e047808d0e1a321a78bc67d0f5934760668b1a9a3706741b54d198a161dd268ac3dd05f5343605b82c49a0f03442e6852889a70c8c6b544d189a6134253bc50d14ed33d6286850b018e2154630c1bf05c530b602d85890eea0abc6864b498f7a0dc43e74b23893e161a51fc681147d2976213877488ff2d8449442d398c20c5468a893c80b70b4c616894d00aa016c7db808f0112121c32a847e85a7016c616894d0c1e0b4c49c894901160224037806d00e2341c4928cf514ba04345a4875f06520c7c4948ab3164631ea5a4c5491a0e249402d8c2d129a183c1698cf512922d244aa87790f392976616894d01ae297267acc2d129a33d452e4d07985a253402a805b1f6e2d24047808901d6159c22e86850901327e170809b167d30b649c8b4912aa30b42ab8944985b016c4a48b4917eb30344aa4bbb90362e1a317c0c10219083e180820f05f5016e5a4895500b61dec49c405b8d222d244aa8607129a1e342fa808f011a022402d87990a92121c242862f08923104326405b8c0e182402d895916922554047808d00de01c45dd86e71f71016e68d805a8a6b04d41b4405b969225544a2805b03e7155c49c405b9272016c0568535169225543bb876f00de01b4038805503e6182430584a30b0e3d7c21041f383e625142ce805b015a2d244aa877700aa3edc64f851b0eba28ca02dc945169225543bb87711272167402d892517ea0c0c1878315125a24d416f838d06da3c5c4984bf592722d244aa877717ea28c449e4bf59692255429a81f3128a1dbc49c85570a822cd43c6894d01ca297202dc08b03e6251449c8b4912aa155c3bb8089022e043c18180d714ba016c4a641f38a6a1dbc037806d00e201542a481f30c12182c251858708422fd449c89250c16183442a8b4912aa181c4a6878d0eee30b43ce8cf58116022418180d7021930b65a489550eee02b47af4bf583e62d244aa808d01122fd40f98b4912aa181c4a6878d1e712fd6181830f062e24b449486b7838a1a6411041f38a922d244aa894903e6183c68e41f38f961adc4a48b4912aa1ddc2fa895103e6305235bc94916922554047808d0112014c33786710cee2534494860f0c2634647e28bad0e8e197c10f821b039e0cbc40f4535969225543bb85f500da01c402a86b712ba1edc29a8c2d129233d4307895103e61b143128677125217947db8bf499eb2d244aa86b712ba1edc29a8549185a34744a44c2d969225544ae878b0b6a1fb4303860919e914d661686b7011e023403780711a0e252430386910a6a3ee2683c945185a2d244aa86b712ba1e2c3e5805300aa186c37a8bf116922554047808d011219bc3388747090a19744a64c2d8d6e25744a2860f129a18244a48b4912aa19c43c58bf1992224e235bc7cb00a601545f886c31f8a14d437a86151a0e3f1c61686b69f8f023c044807100aa119c7db847e9a0f2fc43e58fc5129a14d45a48955129219c46834535811e022430586910c5e120424385351c493f1602980550c1e181c37a4d198c1e181c5614bf197e21a144a6866f128a24e45a48d1912a93f0e44184ec985b01bc03680710ba210842ca89448d6f185430b8855169225543bb87710ede01bc03680710f9a1f543dd87bd06da108449881350d6e16325f8c08f011a1d1c3fc874c9693023c044807116922fc44a486070c12182c2af869508ce12043178c2c9f8316643e64fbf8f02303a644c6f9154d30b6047808d00de01c43a3874d10221c925f8cbf10c362d24047808900aa3edc2af869b1f812fc67df866f0c362d24047808900aa3edc5f8855f1f812fc6337861b0c1e2fc432e8c2c97e3023c046805300aa32245f84fc198ca10bc2404fbf9692183c49c8785188d3ef63ef89589f7715940654b49969224e25e2c77f17893ee639287469693023c044805516923c147dbc429088d2d265a4878119cb) (ReplayFast.packedGroup 6 0x2ff602a894900b632742208bfd0eea327421a89390ef607cc4a2806f00da01c427a850517ce108264ec05b011e022464e4caf80b62b1a654c0551292016c5d6863a993b121c240853108aa340a64bcc97127107ce02a81f3129130b602a8949185a07ce2a481f312aa0c845954c2d86c22554797836112aa24e43bd82ad185a027e49e879d00b61e344a6845d0eea30c404f4c2d86c225545c8cb9112710d861568055129225141b08321127237cc0fe893d124a06146438c2c992f01544a4894500b6043c3c0859d0d86347a643c015037e2cfa616c94500b601bc0368071185a17b42c98fda99070aec3ba4bf382fe2fca63ec3a318cb206c3f04c638b7216542f54c498612357464d4c2d928a01bc03680710b6a16dc2108fd71859311e3be8e52981f0ad41ee82f88a5b16ec2964bf1855a037c18f82fc97cb037c19288c6975b01544a486c30dce2eb25ecc78918f92f061568b3f193e00547cd4bad821e25624aec7811f691f563478aca821f2eb44a2810f189224e43c0859d00a201544a4805b00de01b403887cd1b1e1f543ac842106da25745e08955067233d43ba4bc1823a25124aec0551292016c4ae4bad928a043c62489390f02167402a894900b601bc03680710606363c3ea842106da257616e81bf1fb1043e49c8781128a1674037806d00e22acc0878bf117820c0c49c8781128a16743e58a7312ba204c5d64bc180e201bc0368ab312aa0c2449a894512721e042ce8bdf0faa24c41b68be48f5301544a4808d01121a045e0410f821e1d6449c8781181e2512087c939128a043c2ac854b188e24f2087cc651262318c4aa807100de01b45598c4912721e044a2859d00b6320c49e8bd9186a355449280ad086a043c3ba893d12721f2c4a2808b0112014c0288fd7065a04340668ec712ba32d41ee83b71b260be2087c93d00aa25244a2805b01160224037806d00e2108466480cd021a043c1a087a91cfa143c3ba4c8380e201bc0368ab3189224e43c089450b3a016c6238f2d17ad311e631895500e201bc0368ab312721e044a2859d124a158c623811698cb01c4037806d156624e43c089450b3a32b2631c939128a1e042ce87cd128a24e43ac811c977f1ef45df4c4992721e044a2859d0f9a1ef415a8930983b16fc5c04bbf8f063dc2561c3410f6129a63bb87cc91830ad445148ab954e2572169c81d1cfd015645582d312ba2044534895911562efc038806f00da23045598ac3183a015449289451272045c2ce8c47867e2fc678c893494d322ac169895d14d225346248c1d00aa24945f889290ce6311c6e44bf1915601546b38924918322ac02a88c112492b0e45583610d862fc45618fbc97e322ac169881112b92efe02a89250aca22ae4aa81f3177e22ac02a892512aa2fc43c7893d01be022c0448561022931162a88cc89827065c0e54bf1977e25545f8894497eb08e435d4bbf92aa0154492866f0ce219dc4a68faf12512b962828ae4975b0234045805300a23ec420c4b7383b60be2562c01501912b0e1698ca912b925463838815125b0f344014055928a24e42ac82d312ba24b44068055129a25444aa8ac50ce21e145f5495185a625746248c630d362f6a496c2d312ba24b4408869b05a6257430d808f011a1d2c3838bac925b24e44a2855900aa2fd44a645859f3600542c246298aba303202ac68500a916160ca8b3e813f1424283885480ab027c169895d01d6186c3868054813f3114169895d013e1c5c31480ad12a224b430d858503d20ab4190891c813f25444968c450d120b4c4ae805b0cca115c5fe86670c36014c0288cb503d23aa419081cb123a1eb416e80a1013e202c1d9495185a625744a88a6912a92546169895d12a21c5c075861b0f2e1a1402ac05b011e022402a866516b6115c2b38447090d254649c80b705a6257430d89510c5225545b989290d1a2b0a314c9390f0a186c047808900aa320c344893d0c523eb25b9c9390f0a19dc0d985f905a62574047808d0c4a1b0c38686850e8d29a64088c8694830f4c5dc458580b60b4c4ae847f8e1a2dca169c07100de01b423f8ab30b0a25543c589451b5e24945f8847f0b0a255416989350c36014c337867712520cec7ea8c1288ff24e45348959128a16144aa85570f161de423f86f7154e24f4520879888ff16144aa878b0ef21e64606847f129929a616989350c3629a45dd4585927225143c28585129a2efc4ac8cf31f692efe2c2894d05a624d440c8b13125201c4037806d15822acc3c287e9011a022c1938417083232741b68393126200043c98c7b0616325a2c2c2d3126a0c9c1698935177e256440c8cb30b0a1e44046808b08320e4c49887c30fdd314e3398b7c977f16143c882d3126a207419387b7011a022c6f284168b0b0b4c49a808f011a1bdc40e8cae85a7161449e82d30c36023c04480550abe1a6c7828fab090916164a28eff124a06143c985bb0b0a0b4c5df86f70fd2016c037806d00e224e43c28fe71fba31941908ab318a616742c98959084233ec4a687750d1214347544fe7928a31144a68cfb12b216742f64c6592723bfc3c985230b0a0b4c5df86f70fd2186c7ee8fe700da1a6c6328017003203a47cd4fe789ee1e4c4a285bb00b61a2456686649dff16141698bbf0dee3bfc4a6894500b61a0c332844912721e4c2dd8e829dff))))) (q (q (q (ReplayFast.packedGroup 6 0x2c96412882705462c92807c80318ba0c02806c051038a3be431f84c11ef93e460288f90a0170974804c1530765401e130825f05c9401606283311c11400e308861310d940060288689090211f42b280448d530144401880116be05dc1f186a89fff014447186ba869b0144009834c9ffb014471386e71add32a602882fd0cd232a43334ffb89c23fe6282858f15ca161c7fbc1471c0936f60bb8dbc9feb19bc33b867514322884303870d16b53fce7f8850d0a16237c3db88d69fe33fc451787bb14093fc63db87c11405356e4ee8a171396286c6ad896e9fdf1afc35c827f04753fb61f28fe780a20044007801310c93f7635c86bd0c2e3f6e13e823a9e67014479987de9fb3054416f4fd780a220640114fd580a21b9c6b788a89f7b2a9c4d44d79867a20746bc43478ee21dbc0ba83469f63137421584a09f5f006424d823c9f5b1a2c3334ac78d1a2b1a7d5c0e506013ea60dc8e389f4b0af415d88969f33005c0744f958e4620227c6c6710aae2c0a702c16d1c093e2633f86669ee304b41b44f5f8ce2268a7aec1e900ed3d2637c89a498eb1a7c63a4f2d87ca0f8c5594f198e26200278ac28d0e913c461eb83d51565038e07180729e1b05cc0554f0b9d221d2a10ac051042a0112782c00113293c0e0ef8bb881db03b42f64eff89ee152c2934ee983ba0872772c1eb0ccd3b362ce89489d7309741b14eb78f6e2c2a759cb19132d3a362cc8a729d0f1edc3f64e7f896a128a729c9b7036625f271bc58f0b0e051c09b4e2f80ba16ca702c0a3026d37160288805195220026aec051001e38523d9c7b313b616644fc4d1f8762163c2c381471a0f12fc2d94d0383be0be267dc0b7060e3e320c9c19103260524021811299eb053c1db4cf386560dac0ce81ec99cb0f8c65a4ccf8bb21c744004cb58e3e200a659c0510022004c00788de995f120c24284b9088d32a60b98a9a993b164c5314c978086088263ac043043d3176141805b80a2016a627c0510bb63924008800f189300ec01c8300859f0c2c1674007857e001a5d6c7911759123630a848c978b1e247c146a38d462f124aac79112a930b615c8e048b6301440a180628b5b16b402f85b0983700d47814c1985423ba2076c54f01d9001e3f4800697af156475b4bad8f7e333a5d4c55d18d52e4e0198e86891b12347d24b918ef23a32300c7890c01252e1868f1080d7020c03548d191a2252a5acc7931a0d2c9e1838f48964b0c147ae45fd8f0e17f21bdc7bd06f52b763bf8f0a9583155478645118f0a1442531c78917ad28c63c48eb292b3139c71749558bfe306a4a6c76f175106c633981b092931dfc5e749458c1e3ae249ec6f91f3124e63888f14926b153462e49318f262c92494c7811ebd24963c98f8892231dec518401d8f0e00722e3c7c10b8d02c63c480b0917f184c71b48ab8c2e3e523ebc3230fad215615a8a628f5309ec766435583460d5235bc197117d18be3078ee489af120c26b848685cf0144008800f002622320f9c3051241043e1c0875f0e9e244204fc0510022003c00988ec811b2e4c044408b81460b9a044c051001e004c0088c3c80e3263c0f18a1e80df0cb419489830f1e263a036c05116b1016e0088dc480ab27945178ec713e9014602a89490d220142029c1c90c810146045807100de01b40448ab300a20c24183895503e62492028c055129201444aa808d19c9014649c894500e201bc036808915661df42ab80510ebe1e72028c07100de01b40448ab30efa043c163808b00e201bc036808915660dbc49882b506da027c02d805100a6065c3178c4f1a0a24f2029c08b00e201bc036808915660dbc49882b500b602344ac877506da01544a4805300a23f5c60c8c4f0bce08f2317c07100de01b40448ab3128a1144045410f80aa252402d81a91859027e038806f00da022455980551292016c31f89390f122514045844115ba155c228809e811b043c361893900b601544a4863d0352023449289450b3a01c4037806d01122acc3c1808b03e625542ab8c4883e701544a48117865a07f2046c08b00e201bc036808915660e041838d0c8117022c4aa8935064e0232047c3930fc5023602a89490116255434a8935011a3e044ac408d80aa25246f9893d0d2a325a045c93900aa252404589290d3224d404681f312b1023608786c3128a155c02a89490d3201c4037806d01122acc047808d0c5e0c0c1878925022e158449e874d0e8e205437b88aa8c5f2cd43c687a91299022e045862f12b2251408786c31272155c04481ef00aa252402d80530c7a07240ca807100de01b40448ab3061a1df47298b270f1a24f4657894c8c5f022c0f9893486c3155c3d041f3811e02345d6881b0e99022e02a8691129102265c8836112aa1adc4948089062624d2044c055129202240df808b18e902260448055129221542208ca9011719bc1b089550d6e24a4560893d0f1e07cc7d4408986c225545c886b712520c5c49283030116022406b862e98eb01544a4805b185b2eb431e46b797220c0c02a8949011a022435b4ac186c225545c88317124a158463a436197220c0c02a89490d2a37cc49e8361126a2b0464e436183e60d825c8c055129230b449a8b9115821a5419989591be6325c49e4b9183e625547978b9097fb0c6c1e982f8972325540f98bfd172224f264ecc9712b1) (q (ReplayFast.packedGroup 6 0x151a724ccfd169642245bb83e30c6a16d42ec85d11c923bb4007809f002222542108ba90b2623c2844c2ad16960c045bb86350f1a1e3c84485b5214625c44f789cd141217642e8805b18ba27f413d81850aba1e343a78803101a288484e90a506c5428e2da81eb00b61c842ec85d512d227a4401880d13d627144fa8595175142261568b4b21120c02850c1eb1bee151a84ed09b137142264048be78e2631725a5c6350f1a2f9c072908912e228242ae8b4b213a42844e68185214616d42e889fd0bda164c4ef50a587322d5c51050a3a12a2a12850c0e5055a0c6c52b838d05f205941b18d93081e09ec12780391c2a08f47249092a13b2d2c8448be701ca18d4156878d213a273418d82f9102a425440385d91aba09d42088417213f0e840c7509d8f1a42245048be701ca2d2c3c690951afe27f44dc874f10062034510909b86e22b8a5a5c78d211218d44b880cd055a0ee41e982ef141227340c283150aba2d2c16f80ad01ed2d2e4e68315169542665778a20a12f054406350958e2a1c4c70a50938e3a2022848c2ad063a340a844cbe701ca41e4844908b0cda119429e904b1ab9423e3a78759211b1ecc3e8508b8c26184401c508997ce039417b81eb1dce3852843cb3f018e41c602e81ca97cf1e343c789ef20f22f9c337907113da181c841c66720ef07ac0465071855a19dc4c1831d03c6408483d8d5c97cf41c431a80e9014a026c00a878f0f1a27bc83c82ad17ce0f8c17782f71aba342c271907697cf18d43c7896917ce2714838878d13de41e454989f5210627aa842cb191361420e2da8ba9210316744eb4be78c6a1e3c3c689ef12d20ab43cb8be6a0e318d4074809b002a1e3c3c6907113dd2f9e1e984d313060c5c5f35071a09641c422d8d5ca0e341e415690710c0e202417782f720ef2474839c68d0cd541c683c904b055a19b481f82f103c624725f3cdfb0f4118d6156831f17ce41c4839907701b641e483d8e150c6a01dc0f4861320ff116c336507d837e0b8231ad07701b641c4156831f17ce41cc83d8e1520f2037c30884610c6a19b405682f710121e3c4eb87970eba1d3c2ea89eb146a30ac4f4507b83d60f8c17c4635a0e618445f3907701b641e433681e30c6941e639087231ab918d6839861120ee2f9c33682f710120c7c5f3907320ee036c06f8e0b0c2219b40f590711c2a41e42ea84df09b20ab45cb80190b5a0b8416f891d0c6a0e7a83cc66f0f1e260c4e283130f2e28d43d0507797ce41cc156831f05fa0bec1f2907103d200ec03686110e42118471650759c92141c2a35073a0e20c7c156878d0f1e27bc5f889df20e6141c01d819505c202b43c6878f13de14144fe878d0eba1d3c5048557185541ce3c6878f13de2f9c18f82ad1cea0f941f182e70bb23592838cbe7063e0ab43c6878f002a035c0608b7705fa0bec1f2907313de3e6c28480ab20e208141705073863e0ab406b82fd05f62f9c1f2806d07c6030400a81e30e4241cc3b7903f123941ce06080d7055a0c7c17e81e3002a0ab4685891ca0e304340a0819097cf0c7c156878d0f161e3c4fb8a231cea2fc40f48be720e200ea5f3c78b0f1a288c0f5878f13ee037c3ae874f0c22118c28385430a8e279c2a48177142201b46dc8e29140a10d45f350718a123b2266fca23132626ac66f8a1aa0df13dc3c9876ca0db1af435c81a504753cf637f8f3ca0d70c94594506987ae200a832cd4110061c4c6ae47dd8fba4192833c0c505bd419616f80c515e9418e0f182fc87d71dec3db859d0fa224441f58b36a0c3324450347418e821cd4131439f87420e7c031505f8b12161c096849700c541763b786c120b724243d450598a16143444650578aae277a82ac81d1a7d414e196832b008936de1cd8db6a0a30c741568f7ca09f1f1c3e289b2a09b38cc0ed803aa0970f8c7ca50498fc61f7c823c6ed1c4d217e1b6885ea08b1f245824235846a0042821c723100541061c8838f00c540fe33f808ca07b1f9481dc39d0736018a81cc7e30fbe0e741335037901a3cda81ac3dd181e202418083291bfd40ce3b787211012138c3365031878e0be2817c98306262712816c3030f3540ae3bf878313413f6e1af8fdaa0531c24385800ea04f409c30a861710d9409e35c86bf04fe1c241a64ae38ad2380c5715025a04a262433a8a12a04b19c433b898aa047286433b89909eaf28342c98a0080a301447ab4f7d80a23df27c9c0511f253cde0288f369f0f01447c3400980a20022713c0511c4d38560288e1484cf01441334e1180a2384242cc05110b122a602888a89973014465c4dfd80a237f2011c051004537de0288df69b7301446dc4db380a236ca6c8c0511b21354e0288d5280230144008400f80a2003a009c051002539260288e48971701445c54d6180a235825d3c051174d2de60288b78991701446454af580a22bd256ac05115a92abe0288aae950701445414a7b80a229ea52dc05114b5011602880449537014454d406380a2018a48ac0511229238e02888e2915f0da41b1816f115d2e263c68b88a0431a14387901f88b619aa80ec05100b6003c0098011007a19aa62ac32918a9406e36b86bc982b17e460a501984ba073a80bc36b202b051409c5013865239d2808c0511c4e1f8412f82e284d70144009826a815f1e0c05782c89a6701442ea85d71a65) (ReplayFast.packedGroup 6 0xc0c180876f0cd219b433790bd216d14ee3c5878d14461e3c4fb82f51fa207a44f3876f0c6a26ac06f853b12f219a4563867f14da264a17ac78b0f1a288c3c789f71e5e3aec07380e505ea07ac0f48df700b6235c85f853e85eb3aec3c5878d14461e3c4fb80df12f2117417a855b13cd0bd63c5878f13ee1e34511863513560bd44ea8ebb01ca422c18490b89d771e2c3c68a230f1e27dc75d8f2f8f161e34511878f13ee117479750c188ca35841ec83db0ca93cbe31a878b13560bd44ea878f13ee3cbc06680df12f215243c589e719f62842797c6350f1626ac3c68a230f1e27dc2a38f2f143615844bc89e721822f2c4c950c18d1a430285ed0a9217943060f18c310cd6294c85e83009e5f1e3c3c589f70f1a288c7648f2ea14f31743344f2f8f161e34511878f13ee151c31a82f50f2e3cba51fc607147d3cbe303867b0cd230c433281e3217a0d0c61690c511ad0bd631a878b0f1a288c3c789f72192429c0f582f51e5e4334597805b18be039c4bc85470ba6284450289ab0eba4302866c78b0f1a1a1451150c1993a279a797c6350f1626ac3c68a23214e078c4c9830d03d243243c789f70c22181c46b8e3d01ca2b9a17ac78b0f1a288c85381e3132607a4864863513561e3c4fb877105860bd42a1854921820c3479750c18f16430471e90c5888239f2860c78b218a26aa853d0c90c6a1e2c4d5878d14461e3c4fb90a70ee20adc334866d0cde1a1c3878711132642ec18680e715cf2b9c2a150a7a1921e2c3c68a230f1e27dc86590cd219e42ec1e787112182429c18050cf8f161e348108a22a19b184c336870f0e220042865c0e707a20c02857c46507a20f3c85750c98f161e3c4fb878d08ba288a863c1e3158d43164c9830d0f41430e231866ca1830ae40f583cf1f5542b61919062a14b0f1c1b24c0b83c60c8c3438b4b9952134a536cbcb1435198613b87488c6b1e343c5878f14da27dc511845d0f1629b43c789f7215a3f44330878d144618d44bc82ad0eba1d3c6058b4b11ae03947d58543160207ac2a489d51422279c852800f02e2174c0558a05015a30aa852c5b50b9e429450250ab8292063a5a5c6610f1629b45a581750f1a288c308863512f2302c84c8993062e28442ae90bf002607ac334867f215542fe3c5878d144618443c789f709ce21e25a5c78b0f1a29b4511878f13ee42b47e88c0b2132264c33085b50c6a25e415683010a862c040f589d514222d2c70584e70026174c50290a513cd2d2e5a5897898171e2c31a8a6d12f21e3c4fb866102ee42fc508855d05ee1e3451181eb1b7228140f182ed215a42f4156875d0e9e302c3328607123a02b461589e698171e2c4bc8a110aba302c4c950bf8f1629b433090ad217a1e3451186850cd542f60bb84e7050a42ee007801311ad42b63c58a6d0f1e27dc3c68a2308ba1a1461850a989ce05dc14280108cc31e2c3c68a6d14461e3c4fb845d0cc21e2c3c68a6d14461e3c4fb863512f242d485689d5062a42a446b86110a0e151c29f82f70a9242e67978668a1531e2c31a8a6d12f242b44ea83150f1a288c3c789f7186219bc85490b795ce1512854c78b0f1a29b451186610f1e27dc0b990a8a15b29b43c582ad0f1e27dc3c68a230cc20c6c1e890aca16b03942848546a1670bbc16f50b187a201b4156831b079e357417e50af80224222856d0a90a8e0bf4284850703d2235a854c0e505ee423c853d08b0cd919863c5878d14da288c3c789f70c6a25e41568661214e039484590a90ee942ae84c8e3d0f4142a6072909913260c5c28389e711ae156c7978c30a14f35442a38fd18a12141c46b4661855a118c85383011aa219847e888d6a14f0ab4072853b21161dd284ec71b0e323572847c70f0e223572605c66f18152d2e3378b4a96af1d2c3a1825b05392d2e2a48c0a94db0ab43c68b4b07ca2d5c07385db16ee0c0453689cd10123fd62ed80e707ca01e46a8866320ea151c284807294db2d2c1f28b570bb62a8415680e705f60c743c6874f1fea262c4c8870d14da35fc4be898506e22b8c4c34ff596962d5c07385db0f1a3fd42a4854508ba415e82b8a089feb2d2c1f28b570bb61e348478ff521362822847cb4b07ca2d5c2ed8aa1055a039c17d831d060201e43c68a850e1a07b45108d93033a0db41b58133211d3fd65a583e516ae176c3c68ff5213626e27fac78d169601e41f28b57055a039c18082fb063a429c7fa909ca14f14146bf870d03da0684668509d87ca176c4fe909b8e1a20227facb5716961d3c84d83e50bb62a8415680e705f60c0c7fa87a096af2d2c1f2878d0f1e27bc5ab89f51bf71c345494b5796960f943c7878d13de2d5c4e28b0102ea1c3440a880696af1e3c5a5863512d21e5c853909d0b6a175c6fd89eb13d206145ab50a78f1e1e3438689eea13b2d2c1f28808a1330ab418e8d6aa113118c232800f007939260f4861300221c846f14b4ba1120f8c1ee83b916962ddc31a878d0f1e39244b889ef139a28244dc82e7062a42642ec8a949c9342241f183dd16962ddc31a878f1c9225a44e289eb213a1c3440085b513ae428c2ea89e9214b164c5d450a38026003c008801aa13b0c543c789b107721ff467f8aef13e93d76156831d20c5392684483e3169639243fd87fd0caa119483a85470ede14247ae866c8cab407404486550ede))) (q (q (ReplayFast.packedGroup 6 0x1e446b4510d9a5628542ff8a12a21728444f3854b13ed44265178a2718122882750cea113ed441e3db87b914513a865088ea113cd44163ca8d68a20728644d48991220300344a550ff93e616ec50650fd852a098a427ca11109e28b287dc5bb140d43e60d08774a1ef167450350f585ba0b8c19a80c6a1e71dfc3c089dca1df43bc87889670aa6276a878c54b0a9e25b2877c9eb13ae15644b4503da1da123c81e50ed8b160d4c3f250eb94a21f344e1859d139143a622384b908da13a2873c39d00c5439618182fca1c7018c24b8d529ee30abc35d86d916f23e447b850e182e605b41b550df80be01841da50dd9992281286dc00d0ce22df2660c00d198143662ab8a109647142c59146fb83ae1bec327411d801a047285dc0112175435e1e78416a1ab0a6c343821ea1a729ec1d285ab11fa0f1c0998411082a0c940c74f65855e3d92864c7850c452fae3bc8beaa0e71c243858d5ca07f018c1cf90669dd306dc7744f678d26403277bc71710111e3e3b882e08f1b070417246a98c0e1a04333463588ba41ca312c70d10f10bd62ed85d900b5043e3618a50801b1e3c3ac863505ea00343c686a91336260c3868ef71b2e27143128f67100620344fa89eb021e27b433d86670cca07ac27190a30bae27a42ca8c9a821f1e3c31a86a913360bd43c6870d1b2e271400689831dee18947b38803101a043c4fa4f678e1a0f741f183e51362428c27186650cf61ebc4f646258f1e18d4354899b001a260c3c6860713da06cc33b860f13e23bdc17a870d061a1d6c3a786250d861b144fa880d14fe200c1b683b907c60f941fa90a3051213643a44ef785ea1e34386878f0d5200344c186351336200467f881513ea27147b3860f0c0e27c44f686770d8a3bda7b3c78f0d520bd43c6870d150a26c467f89f5001a260c31a899b061a3d9c49089ec9ecf1e3417a870d10120f8c1f2903e9c93181c81f4e1581ae0d0a3fcc171056a0dac6de825304791aa63c6800d05ea18d432ac6550bb6176435487fd0ff233f46278771011133f62ed85d914da07ac67e8771056e3aec3364cfd83d60c0429d853d117d29b615c800f03d63eaa354c6550bb2176c35480e50572003c1f1900e8d5319542ec85db0e1a200c35483dd07c60f4c7968bb91fce3924044809f0c0e1ebc444465594da195467e4a6d802a42d453683e307ca4222536d0b5057220243318faa8cab19544048f9514da354475d854720ea1dcc01d83008cab0f8c1f287fb1c92422432a80770c222f3417b866c8cab385432a478d8f1a3d9c51090c9141243462ce89de9fa30adc0394f678f1a3d9c17a8aa107c63f42864cf670f1a0bd486490d1139a42fe1e990bea1a31e3431a90cf934643363ac8c9aa1931e3417a8f67144243241f18aa0a1931e347b382f51fa2288285fc81510093f465508a9507ca0b9a7b3c6350f1a268c006898b061a1e3c4f782f50eb216d42ed85d90ba2282417389fd1fa228842ca90bf12e23d9c862cc9b13992a4e549836a9ecf037c2ca89a320d63d9a85fc55d0bda17ac3d0818509d619bc4e68715102a0a4c3a54ad395a61f8c1d38266a0f3037c19282fe9fa31e3417a878f13de17642ed82e7193b0f8c0374a9384f60c02037c715152500363c6800d00de277a615c1df06012ee61f183e500252236346845714a51e2e19490b887e71a3480f406f85ea003403783f30f1e275a1f9c1e307e601fc3c586131c920f8c3918d510cda14f47ca478b83c60fcc03f853b07c60f4c844878b111a19b4335876f0c22422c337854311da152418487a0911b0f8c844878b0e42004c47843f383c61dc415c82b71d7619b439182b705721dc40f1866d14da41d4478406f8c6a2664006c2f50c6a1e343c7800d1336230c4d1400d85ea1e3c037830306120c3c1f981e3118627144b483d3001a2ee485c877120f23f421f9c06f061e0c2418182f50f1a1e3c4f789cd12e20f4c06f8c2d20260adc64e8c8480df0bd43c6878f00de27bc44680df12e2156c61590bf1442282405b855b0eba1d3c1f94c2b816e1d743a785d1141230ac4fe4217851e085a85fc78d0f1e27bc06f8971019a1e3417a8ccb139a156c67d8a08a0f742d42ed878a9ecf2f7c4dc4bcd8026117c83a488d8f1a01bc17a875f0e9e32747b3888d056e076c006830105fa27341ee8329137225c41b78bcc9ecf1e3c3c6806f13de0bd483d90bf14120f943c7878d00de27bc15c875d202625c453185910b263d9c4fe50bf801e11643c5507b85720f8c0ef8faa993b1e3c3c689ef05ea1d7428384550a862b942b089fd12e23274504406f85ea1e3c0f1868d1186407c037872321460f9483d83011aa20ae45298457003541ee17a878f1186078c346901f00de1c8c85183e5019a036c0708969211619a422b801b056e2ee44e2855b0f1e33ec4f5406f85ea078c346901f0f1e230c0f7866b0cce115c3b88613003642fc85183e320f62ee4180806f138a03344b489eb0ab633ea85fc3e501c20c0280fc721203d230e34681e308ba2b1c6188a530cd61dbc29d8a6d118542e61f290b781b60bfa7e8c6870ccd3cbe05b89ad1832274a75dc463007929b607390788f1742d42ec800e8a7701fc1808fab20f2422c861803880ff0f9403f42f58f161e3c4fb878d144611743c5878d14461e3c4fb82f51fa207a43b9853b05fa) (ReplayFast.packedGroup 6 0xe7600b83530a16163c0bb87fd0ffe1754330801286a7051c0b7813680370d4c00d8dcd0c5616042f3839b073a0d4403184b30d7d16061a98dcd0c56457400d85810772454c8b28177235219fc34a84412306379c46b5165a2a60d4c6e6862b22ba18dc00d85810cde2c8c53b91bb11e201dc01c803d1d0211ec33f826b0a8a460c8d6515387ba006a88ecf9105c5379e46f8b458f6e2d126e6c01b06a616041dc83b122a63ecc6f3911d227a1ffc85e84e7002637348b286bf06a21f926e6c6f700ee237c34d8dcd04d544f635c86bd0ede0d7c2c6511d850a1e8c03a4de78b0e162c3b7835f0d7d006e1a991b50c5645742c0866f003605dc4ac84450d2a379c65987df227a46da6f3c177001e09ac00680131fce16d41dc87bd1bce46ba876c50521d9379e007826b001a004c47885d1146a2aaa00dc353236a18ac8ae85810cde2c8c23d846d0d32111434a91bb1bce23c401c88e50a8a003400d91b90a9a179c89e8e272239379e2868de7001d46ee0b780730a1a16228dcc8f111be239400d87810a9a1e628dac3530b0246d28dbc7fd07cd46d61d89153236636fc8c7858712b2139c7db80611fb936fe1d88dbf00261634223876f00c23fba8d9c2851c9a3f728d8c44500c50d4e3488352a35f1fc446b51ad97da006a8d5ca772322161a8d4c00f09be3ece2868fb2a34f469c4f287891351469e3c1878113313ce62a5859d1e7146967658976a34745cc51551a1801a1e6a8cfc77b0eee27928cec0c3015546661568c9f05f946561848910a32728bc3c88a20a32334942128076a31b0004815d02b23193d267a489a2a31b28643c389a8966b003459a517d903a2b42876c5cf0026003c63c435d944e1be45104353a2fa0ec41ae90ed0fbe1ff42c0918d0a160d4a8c6c3b108f6464c2c6813522f731e46b6514980723e6a1aec58122fa0d7434d917b0762454c1dc915721e610d4337918d0b6a4524007826b001a459a8c6c3b10cde29dc2c3850b0a0a463c47888e5214645fc5f6517ba1e60ec48a984350cde4644009800f1966386e44c88890d8a386a1aed17d076216048bb858d026a0d748bd8074a303279c5088c91145945f61d8915308f216048be918d23020f9c8ca8dbf231e161c2739198a3370ab45cb51999036462c1fe87e6a3030ec48a991911b7e46042c5518d8762454c23683b90cde45e48c691951b7e463c2c391978d3645228cac3b10b1a162c28591938a0a14346b6518d8762464421a8dbf231946462ea8587231f142c2868076a31b44cc2c6858b0026003c0368cb30ede1ffc44c88890cda1a8a6dfc013001e36fc22351498b6a173c8bf9148a317206c3a4518991961f928c3c7850ef6285a8c2d1850f861efc4dd518593821f1c514517f801a45fc5165183801a287c3c88a2ca3031ff43ef517d8b0245f28a7c09d229d45f68bb83e300f201f41d8858722fa17928bfc79313e545f623d83b10b1a11b42a180a305e600e48bdc4290ee945e671589bf0f8e289a8bbc50b0a1a01d28bac75f0f22277c4c58a1313460b3c4b85173801a27946488a0ea2e327945f689f4a2df003455b5061a0c227728b6c05f00c20eca8b5d16b0eee1e0c4d3516b94561df44d445818d2216028b1c233034d45661ef83e1002116068ac8581086a0ec4236916302ee45a61ec8010a2cf455c3f88e1ca2cb1dbc1a9c7e506a616328b1c8ab05760ee433790ed0b16161c879813306be1dbc008806d050a0f7c0d388bf035238748868627142624f450a4e1d9c3a28ba8abd10722ad45864c98fdf13a945663489158a2bf38343e189bea2bb0a1413e86baa2b71ddc3c089e2a2b3160400c84470762454c02f8015026e162c8a8858d0a0a17928abd12b145d455686c89e6a25344a451650f3a1e628643c289e4a2a705dc0b7858aa2a30f941f18010a29f050c09b4c958c1a32528a6c77d0001452e0068798a2931fc48925147822604540a480c8a28b003489189f2a28727842ff89dea283141429f513f93c230244ef513d955e1f9289dc39f22730c6c16e5137936213dc4d745818d221602891c00d0f2a287a2c0c69b0b0143de87b89dc8b03160403d80150032111c02f8137224544ce2ea858aa247111c030805f076201f403d83b90cde1a1489183e70b1616342da85cf09ce1dbc8828a3521c62a0c899911aa26b28a451786a3143544ce89587f0a263443481586270d4626940d9898ca20b44146b489f6a25f1e64896c7770ef22862895c7b70f7e289a60ac77f1829252e51689931436252c4d55129944a24f450f5125945a28bc4279121801a3f32049c0931449447e50a86f91425160634d86910b01447672a87a0a23728b455589e6a07b287c55589de8b030aec03e80190cde111c1d88061097222ac342869f223a1dbc2829123207a139c2c0911b03a2065c5c78369071a446288dc4e700fa446c51a82bb06a2069c0e9911f1ad228cc874ca251812287a81ec0190762448c337844700c212e4342869f223a141445583b9207a43a437b8a35223e35a48929120a24f11444e95125a20e1fba891c5d50e2643a288ec58d0b0e0d4c2ea84e7223944865158c391431447e5168a1b001a30e288ec07d22371f941e39119853a207c3a4511785ba0b8c88ac31f018d444e19b82dca22328bc4fa85bb141d43ee87d89eca21f28242dd89ee9ad3)) (q (ReplayFast.packedGroup 6 0x22ac23691df1e61189e1a990f30c4d3cc68a28353146a3cc48d1525d91ca23c4474925b801a324292cca2f0f02279a8b1d16300214646053801b0b623ecc31b82af088a3e44650812d222d16c615784b307623e4431b83631942447409a85b1046208b48c84e1780fa385a92bc1eb05f1495603d914ea4a7284c4c589cd0f5e268a0cdc2ad0642307c3ba819b1239029e34d80a6a4a31ef4922524fa42a277a840d08113e9485690a8a20a49b0b8c16e8339018d492e5068a2d166e27ca924c9bf145e27d44e98a0f11731f0c2dd88b8a48f38343e891b51382265469189aca48b1f448da9243932a326c4d65223a36a488c4ca4d558f32278c5068d5513e5490615988e4a47f2c644e8523d81b635728faca8323e945364e0914d135548ee8de8ab6a473279c86c8aaaa3b31fc48ec8c70a46f016c6ae82fea3b31be48ec523586060b92919c0a300712bf62828afca46326fc4da859d135d47664dc83bb139943fe87f8a2c99b7336c4f34c0198023ca44df91d913693dde24e8f769eeb12747ba522f936a16ec4d8522d93560c244ea522b855a0c7416e52298b1216342ea8d24a43f1dcc180805b243e00ea913c9db13d6267c58e896ca44b26c48408bdea4470e044d648078e0e201a642c32319092c965928a48908b051442252218eee2e22053c691014d487e3b981e50601487608f8942a2b7456c8cf8a2aa10342044f548bf811222fc61e521b8f0e0b2290cc09b0071485e3bc89dca42b167450452138d7209fc35f521193ea27944d48b1d12ed483e09880729fa30ae47e8423b901208ec2c3520d83820b726dfc66f225d30e690091f495330ac454c423b89c23492053c0a718722ec46df823aa417286c3bc8a2c9b7f1dbc6df8fce8477029c236847b18722ec453c8fcf0e5e2ec422383b100be01842c3858d012e08ea61cc0a7003619bc61c876f0ee6143422383b100c21a1434f86b90d7e383c7f787070e621c240cb8235240e482c18d841703162cfa905c05f22da445a61ccbb118720ec404b5207a3060e7400089bd12fa26fc4ca89c123f70c3447a4c3998720e74053801b0cde1a148c191fb0e1640a43848c5d20e60044472879b240b0c0c17f51fb814e11b423d8c3923f547f630b82350d7547ee22383b100be01842c3858d04771ae435e8e1f0146185c11d854300fa1792816c127026240b40314e1586020be470a8038980327544e289c922be300261ccbb1187143a640a8802a05b3ac40394dbf8762383a67cd14f05c530e6053869f0e0e365c61c82ad056e0ae46b8889711be21b4444886506e22e444724c398036029c7b785d70e0e29643ba861718720ec46df86bd0b1a09ec70283009873017c22340a7803610d43378c39014e1dcc2828bb1088e0ec48bf805f0d0a1a7c8168a830fca356467c858b23f643a40e9877306020be418f8e44a3f745fc9024cf99c0a45fc18082fb03a60c0c67c90e9a40e43a289fc9f1141631c459b4cf9943628b467c8a22a05b40b48fe50c985f60be401c81e51ab940b6886917f146a40b417c81d3227e28cc50b8a2514561b1486440a7976247ec22383b10b1a017c70f868518da029c3ba520982e2453a903ca351465481650d91611459480e51286a3145548061ce879aa05b460c1ce902d137a47d418d8000a05b460c1ce902ca3ff28344ba855913c52f1e50b8a25178e28aa8fec39d1c3947ee1d88586a3f326dc1dd89caa3ef26fc1dd89d2a3eb26f44e883bb225131c64dd83bb139d30e600d84350cde31c42828f6f176229e43428e1b22ee451461c826ea3e706cc4d451f185261d2270dc5d50bae0e7470d51ef801e04da638c68518e13cc6351912f144931c65d8844707623cc42c6805f18e130e618191ef187228aa8f7d14523de1a8c1a951ef944a0d864f08361141535368d787d1129235328f1c2af23c53d3e1ec82b51e9d0d4e4ee89ed17da285a00dc353003647b6214850b186d47ae2ab8986a3d313a400951e78c561dd28f2c93d221d478e15d81cca3c33574839849d0d79477e2e89140a23b0abc88e401b80361a445d851dd86be163a8edc1731ab9476655389b0a3af15d43ff86b8a3ab26f45ef89a69b9b142c00b849f1b992b5640c8ad4a3a728444f391d19356298c4bc51cf93ca13dc4fa51cd935e279c0038998a38f27848e389e6a397278c5fc89f2a39302dc28c51c7927a277a8e2c15102a60b8a8e1c9c117be26aa8e0c31d183d46fe142880086a71a441a951b9a37200048dec77d0ef626628dccaab135d46ce0a885b2a2770ab489d4de7863e0b724acc31f183d0d4e1a9801b1bce15d48d98177097e2ec47db801912b2004a61cca19141e27d42a88c38a36f05cc0b78073057202aa8dac37706e2265a8d7c9b7235b2c644e55197873e0b7a330c2850cc1386e65980130022003c70d4c7198e204da8b3c2b7057201da8b2ca0f0aa227d21ced12d142e1dfc5154353803612fc1d8846d08f22ec47db80170a1611ec1a9839d0b1e45940bb8a7b0a16459c00983e709ce0a648c5516782ee01f42f28d0505e6150a8b2c5d51771454e31389dd1556285a1cec01b097e3edc5d8847908da0ec41dc84350cde45e41ce8de702ee454c8cb8012a2a71a6c14082850b6a43cc1dc866f0cda460c8b34de780360ec45d8850b002e37361a9858e8b0327944fa8bed1455) (ReplayFast.packedGroup 6 0x12d47c8846d99420da413e823c87630c4c5c442438c16183401c40a7943e255451240978a16004c099858e80371a1434d80a700363dbc34883b1012e12fc223850b014e38742c780170b5611e409b807908da11ec29f8a7b1f6e16441218a6b04a643a2121c69f146a460c87c8447003210d4337910d04862f1c0048e270e8206a48a94bc7946a460c8dc91ca88f31a441d88097097e111c28580a71c3a163c0998a7b073611e4236801b0d3e1f843978bc71a2138763488097097e111c28580a71a3d361e4e88381134d355691f89bc9873447415782511b0d19462ff8650978f08a48f44bb1807a00e42a24a9f84a61afa2c0d04106cd15ce69c89990f0a2682053c69b014d0d4e50789b516322722053cbb10b02006c04b857706a629ec05385731f161a8c8c285b50cde1a148c18a83153e460c8c285b51e62460c91c4a9f9e6228b2547c66f24711a8e1cd8a9e8ae7160404b80a70b2215ca2c0c09706a629ec05385d50bae203423c80130e2a3c522b9ca35086a19bc8bf844121f235521b0c2ad222d0d4e04b84bf0b66054c0a6815100ba456c5d880a7003215dc00d84350cde0d4c2e883611c3a1a1434f918303962a3c5e39207246a30e21b0c353176217440538f8b012e12fc2d98153029a017421480190ae616d400d866f0cf6460c7f182411d1e43948c043539762029c21a866f06a617542eb847906c2004a1a9ca3522b610d4337917f0b0211041a986850d463a225d8c0a70852006404b8575097e19bc3d18a6b1eea484c37b8f8b00262ec47f7805d04a643a42d950f9a30e485c4f150e99c1e1f825d8ca350bae45fc2da823114f6446c743858086af270458c89d4814f025c2b980a706ae2ec27c5c5cf0ba6004a5bacb75141538d61b182730821387e149841499f326fc8c98000812f1a6c04b423b8baa160c00940978476109428580970b0d2d3614d8323081d23064658cf8828338d45154097847610942858017118205042c6809723111e6e6488986828305042ea84790476142c212809700261744214862b086a19bc1b0d1f108821a1434f914506a616043518360828310d400d823b1182142c2128097085218ac2c680171196387c0a08441178e01742118f8b0d0e207c5a6871108f21e6a7c5d1790b6a10d433791831e6244d25e3cf8b073a19bc5e38303001a4802872d1791e61409e4de8a2b13c6274478d8a0c9e6347643f64e8f85261054207872f050e0ba48f34e39933206cc4c04e1b819a3162688cd110e81361e7c883629a23478c1b14c1583663052624c1df050d2d36009829d0e6123068f6823a8f371d2413a866c8e63136427387488c57142c04b8f772426004a2c1c8111a810d5e3158c36851b2c9c478423b8d360a3400d80a704760d5c2c188c10f361cc22c1c8ab0b06252a398c7310ee22a747d98c48953b1dc42c18d108e630ec454e428d8476029c00d85b10d3e0a322d8c2bb1b0d0a3634288c106ae08ec3cd80a70b62006c33787e522d62d3438385d10e624514874828c969b460c1d8916b1f66025c81388e51d1e225a460c23b0f3623040534ab7829e02aa54ec58d06b21afa4a5c2bb1e611cc62eb82bd026a3d4c8d443578d3e252c2d8823b226245ac053879b20be08c42c481330b0e1274342801b0cde330c8c1835706c62d348f1873104c50d5e53b8357071e097414686171b2238e4008494b814e08ec3cd905f0462006c52f823b014e1e6c1ab88a2851b2adc472423b8d3e0a340538685047649942d8866f0fca460c21a836d0726252a313c6271315252e91d90e48c4f1be44c6428d8d3e08ec93285b1014e1e6c1468513012e1a148c192610576443400d84350cde252c1b18d93120a06948b185cf0c4d252e8c1902b086a252c8928a9d2405252e289858d06b2460c4a59157012e0aec21a85b50eea068470d85cf00220a4c57482869c374434313428d8d0a08ec8c180a724c20aec932879b0b62006c33792630d3e08b41b1839b071e40ac55b828c953b40ac55b428d934e289451589d1153a285a11dc0a70f36498493285b1003619bc23c823b14f248a409682bb086a386c38a823306c647c41db828d21f20a1a8f8c715102a47c211dc79b003608ea932c79b014e18ac6419260a4c7161c2c484b3025a018a930c0a70f3646ac2898fb311ca003400d85b1112e48143be8af0a40b00e401d9204a4bf04cc1b551318f36029c898905ea4bb0af43ba51f3801a3a3a8d1c4e309ce19b2898c39b0fc91e6e34d8505014e16c421a866f0d221a148a2879b0fca0db41c9869f146a28cc872c98f13c6285c4d381b3107a461c718479b8a0a1a148a28691076214343b980a70b6219bc81591311156239401d803921ca1e6a898c6910d0a16c434f8505086a19bc88691450c4f0d4c3139131232347cc4c85115845a018a798c23906d532264e586c5139d16c605382af003616c425f8bb11f2218dc65082e305ba471409a91148b6311ec34d85b096eb16744f045b18d0a46440538b8f21e6006c2d88fb3055e10d4337869f24ba22ac7989183191214142c380970b9e00441198363071a44941b086a3145626445ba89d286c328944e7898d06260d82892ca1713122dd44e54c89971e3ecc92e88ab230643cc8928a350f3240f451589f3144a32245064f31a322006c05385b10cde10d45c78fb324ba)))) (q (q (q (ReplayFast.packedGroup 6 0x321278ac9b50542267a786c35d0fd92dce15b8b729b23364463c4bd197a22652770d0410c453ade0ef805a86f30de490340a78d3e029a744c2ad05f138c62d086cf14e52df637b8f2884db1c0c5be826d0fdd374691d858e86f31b441bc8da09b6f01dc2514d918c2e387c008870b23f93626385801099e3185424f890897af26e4592cb191399239624b88aa8f37125c0a880628e9323c42ce88e88b970af47448f0d001d0dee30a849f1c3e352c04b413b825a163a053c13b014e1bbc53d86d70e6a1e6c79b91f482771e6c0538691073a28ac3618fb4814f1e6c053813b23ea1e6c50f813b144a1be43df918306f61fb2262ce430bd6209c264888309890dee053837b10360e4c3f3839b94f60a64869437b8b6a1e6c4f1813b014e27441bd89a7141a43fc5eb85052302033406f8cfb12e90dee15a85b50d220e645c790ff0b5229ec2d585051a0a460463680df018e42cc61c413b814e2a0c3cd91830d22029c09d89d124c61e6c053801b20c20dec15a8db702ee0f64135849d0e12406c89e823114f50dee3cd80a70036418415a8db70e920f641ed876f1c3e09aa09dd0f90b6a43fc282801b1e2a418409d89bd0002389c57887e114f61cbc75888e506f603942398546827714941cd82310a6a23943a485b0814f1e6c8c18a2b0276029c50f8a250df23a1a053c9e30d22285c5158a250d8a263c50f866f014e27442e58bbd134d172e50f8a2506360ab46048cf11279029e50f8691142e28941ce8a2b036216d42fb895311b2460c33785cb13e614148c08a0d019a037c2278bd7014e1bec49e89751dc2061418880b501ed172e50f8a17144a0e7451581b10bee254c48b88d90b96173489483bd14922ffc1c292028e930f6c1ec826b093a1c248ee86bc86f746040739073228104ee3cd813b134e28ac3db8691073a006c50b8a1f131e254c46c91830cde278c1bd8749141a00042ce89bd24ce304c5928d8913e628d427b8ec70a4e02c42fe87f102c2306a6c4c5051e2a23942828135057a3a2458b836b0ba608dc0074a678c2e0aec6c847498d221e6c4c78a17134e06cc515839d143e460c33789d11b0e20f43d781b1137a0ad43a485051e2a3f8c30b8eb711ca385409a8d8903d91d264f18a2b0bee254c48b88d913e613dc22787b70bee38c42fe876d058a10e41528a6686f7278c515839d0036285c2fb898f0cde16d4506800121fe113c2df85c1137a141478a874906f6374428888e5164b22ac2d884972081144615e8e8886f7269c0d98953122e23644e88d87107a0dec28882c486f706cc3db85f71c621db41628c1308720a9405c8b2482771e6c5158691073a006c50b8a1f131e460c33789e3027649944de837b0f6e2e040d885f7141a113c3db8953122e236490387f086f71e6c50f8691142e263c1ce8a2b13c6460c2fb813b141a06c400d9265137a19bc2278953122e23642df85c1182629241bd8826a4cb0abc1c6926524ce48a452b8363092e48ec09982370c2a387c00952679d6e28aa932c5b521fe141478a87491ba248a452b8497247537461e483cb04d51d2638484f108b2374209dc98f13a204ec3a492639bc226f23a4ca2b0f6e3adc9148061092e13cc574881f0e9149861ed83d904d5131652484ed02fe17ba09dca2b003616d409d849709e613142c890ff0a0a3c542c79239247722ac09a88e4827716d451581b113c6006c2fb866f141a43fc2ce85bf0b82141478a844f027648e658c89bc827728ac3db92291bca254c48b88d90dee1c0c52488270276018c2d98eb114ee239278ac615093e3c52914c2af1f22188a900c083010a0fe2873c00f0699418636b849709e616a42624db78c4636dc8734af19c4e1f923cdc691230619bc3cd90608c97192c293479ba30619bc3cd92290d2243e48c1866f2402270c5788303061a0c5c4cc896714660ab42a48a351cea48e4458520786f62502900d2290d2243e48c1866f240e0c0c18683170f32324451a89c9133e25b490082ad1cea48e62e790b0a46b22042765229a3063f7a90bd21d223324dc2ab89428e9344643a482730d79481e34890f923062bc2311c36506c604b43114eef8f863bba901c44f104d480672d896c921b185448651418a0a45042a0845908aa03948fe8bb09f8f1edc2df85c11492209c2d183850fa1304e0eb870316f9188e11880628a4b29ec82f438987123f1a267c2511825113e21d86cf0c45107e2678525083e113a1fbc3930fcd0dfe1bf83f69f6b278c7da8a0ca3db03948f4c4550079479e85882faa0a341448b6922aa3c70c4c18a895e8f371e6c4c051cba396071c53d85e6a3b3306c32651cb84ba1b7430481bf1c4e125c7f751b9838e29ec3f251a9877224f28c4c0d7007146062a384730a8145a60a3858ea2a70c3418b8960a26b41048525131871e09541b150a5856a4292892c4a31f65446e8d48a76a22f175478c50e986da32f2872c3db22d114d615e85349eeb2e3c0e38a7a88f30abc09a847914ed3c5622a84329d73142c2c48587025a124c0314e8f8b221f32744c13514ee0d942c78153096a16ca52fc3c714bd0cc6198903e84d7003c1354d4b8e16352a717ceb90391387e24e87090d7138761e48e1e9a231e643d0877713220c5c4bb4955a16a25525e3c499002529ae0308e2e92ab090c2a3474193a2326c4d344798b1e) (ReplayFast.packedGroup 6 0x43cc23389bf145e274c8fb8321135233e4765834112ed119e610850503362b2423390f31c1a0c849718b7113cd30860cd8ac921e644149368c21141e281c4ed8ef113d617dc27b8321253d3086924832118421674977419b9f7245a45048a110f22281c2fb8a0f1de2276c87989eb09ee066c94fcf150ed945a6973916915924a7c4df8a2f13a647dc4d48ecb1dc625da94fd1691592383494f8e0d25ce14148b48ac908ce43cc9718b719c1a26bc4e1899905420eec2c4811916e14b9e8828ac9249245a456490f31c1a3084971c59d248930869718e0d135e275c61089c2a5c7383494fc9e713aa3d644d5526da4da28828b4cfb903353f9606382df05c245b494f4fb9a58a32020cdcac908ce4b143d88565164a0ab42c48775018e1e3c16f819b038245a2592c2ad0a1a142c71992c1167d2b2619392c51591031e04e8143018d119e87992c50b224b8c40e84670eb244148c98fe52489119e971881d0b2243cc592846706a52c962c88b2488cf4b8c40e8591258a119c3d8832125dd119e2af84668f4f0a7c3b592f088cf4b8c40e846721e6164497392c50f4e1ec4190832b231a4b4c97489b08f4f4b8c40e8467258a3ee2233d0f30b224b9c96287a70aca4bcc4d889c112c616ec62d846717a14bce879859125ce119c9798a2f13aa25e44d592f585422c9a979d15f1d6649149754eb39d6626a2233ca6b20120ab416f82dd02a2031c2d98015002e026c25f84bb03962afc58d8205050212041f3807b08cd4bc653a82dea5df43cc977832b23194b9e97389aea5db4bb4977c9c1137e457c92252eda48e469651789d323ee4692975c9f518b625da971d2c525c616443d68d3f21e6441459290f3110a0c84195918d25a626c44d789b525d3316c4b152e793ca4b9658c89c2964b26e45928a20a5c74b1456d52e1898612ec3a652db93b64b6c4cf52dfa26e26545318962a5bb46344d752db93d631444b652d981ca3e6a167c9ab13260b3c4bc4d39936e268450d8d39000d4b5e40b88b514f64122823d0470fc54b5651089b9249e2f7a68ec3b91a394b4e4ca8f4513554b464cd8bbd13054b3e4df8a2f259b283c4bb89d313524b2e8fb8ecaa51b4a344bb45e18c1a1782643c2b1190d4b2690c891ca58f2d244ea51ef801e47ba962c69b06f5494e92989b8a5871f0c3b652c1832a00ea8d6c9b721ee46b2864c2ad2162432295fd231248d4af61908e13055a066c3ba8f9b0c2a4862775c2ad181224f40e983b91dd54aee879927aa5734ad455352b79e9226aa88fd11f14354ad64f086f913cd480e3789202a5670f9404f4ff78b0e3fdc2c742638386098a958c3d507ae09aa957d14522514ab637981bd0c814aae4e1899717b22592954c4e109454a9e0e291c0a54b0f8c40452a3862a2582950c5e70b124a7e12e814500c528ce0068a32a53b0c7c074529b89ca138421980769bbb1c746ee52998cde452a7fdc4e51ff5345e0518d170b1e12d42c44909893a2422648c805050a324294bc91504a60eca94ac16902e60452949c32f036e0b928cbc32f232d2a1e24b8a86a5230f541eb8cb2a51f0a542074dbf801a36fa8b8c00d22e14a364f289f518a226a21bdc69106f54a2e8328802a5130c44577528787c201cc288c50d0a21387e3048e1ea4db277c90a8bd6a2d305141d94fcd896a163a54ec00d0cde3f321bdc0a724da0dec40690370f3329ec3778f3e86f71e64053926d06f634cc54e8a251456285c8b48a0c953b2a7439a8d40953b08dc38a83df1a962a7435e437b814e0dec7b751699d9a278a1bdc799014e49b41ef83e104d60dec88b4dd1893a49fc8b48a5886f7029c3cc926d07be0f841358a2b142e1cd450689e306f63b34512437b9c3e1dbc24e837b1ba149b63cc80a724da4a1c7b7806f1a654a1e3cc80a724da2034832528584fa406c2ba8fcea503203493a526d8f32029c936881525023dbc69992838e2a200a940c79924da029c1eb83d504d6205488b527f96f2387a936c799141a26f451589d106e21ef41ce8f1f13c541961f283e3222e09aa807c2b507ba419480751ef8022004c4444829889620a2458cb75144d1e6605388b121f20034337926d0f3130968f78013184949f61f18802a4db152451a91df0a0a17446e2854099230f9465948b1801a029c337880d1162174493648b1814e2034006866f225e32442a488b0a4f745e46a6923121ee2dd43628b4913863b344e448b1916228d293cc33b082d49de1ef8a6700e949d638388008c57185424f862a953b2a747b752739006445c8a852718ba22002486c50b121949be4fa9081210b42144e2526d946a44ba648c00d192244ba935c865163223b2934c3e122b2004c933c00f11e13f6e06c803890ef1ff47ed858e906b20d443b4c91a4ca259c648896ca4cb15742ad89daa4c7267c2ae8960a4bb26541878962a4771f0c3f65207826a01da901c5a90fbd47f64e6830913454136282904ca3eb3ca44de51dd838248aa8a0c505055a3a2c5f88e750b9e174c0364217941e15744bb41d983b2085a826c50b0a1a41320a4c14902960b7a547c30f12f1239636c88e4814f460c0538a8f145944f615d83689d5705dc7555129985227ca869c27d06c942ce3618bbca0e71bbc1d287e69ddb004c7764e4d96f21c2c7265061802a031a7dacc6d24b932161918b73185a)) (q (ReplayFast.packedGroup 6 0x146a956ca0d19ee4a865418a2a85d70afc17548318f1220c2262c035098949de3c48b0886f31dfc1bc4b258a0a2c92938c01524ed43b62e990ec99fb0f8c67e47f982ee1fe27eac6911fa93ff63488ffca00b0e848024c138f22304a5b5c00d16d53eae15c8faa9f470e5c7d152278e2e49c4307837d16be20042ed808904fa1b048ae84b700da3ec43364831860e20c2262c11f0989153e3c4854e8c3f003430f45cb826a172a600c7e918013e363c28f8c8f4f1d5c3d35211a1de489a715d1a7242135367158d4ca1d71e0c875527785724b62864c31b219134460068d109c6b0f2471a446d855e11b28b0c00d22c12bfe0068afea29b00348a64fcb8aa23f2a67ec72319f9492600680068ff301e43fc501180c24042627c5d9189d401602e90049df70abc77d4a3d801a28f245cc79111712c563c48b149ba317546e84c138ce6304a227c77f089d0e263c183889873018461c51bb82ee46ea897c00d225d458e15d91628df717fc37d4cfb8ab233ea746c7811d193fe62e88ff8815f0a940574db983d636e262bc00d18ad2f4e0068bd292031e244805141863e4502726c05d1c9947b638f927692ab1dbc4aa4dcd9b9a2c8a676c00d19d9466e3bd8cc09a1f00346874c338c2630ca7c4c6071f112fae3388bea9f5318347d44bed801a2fb27d1c2ad1f4521ae006886a9fbf00347ef48b7880e22da6d7c00d1b5d37de0f58df6988f00346234db38c2e36ca626c00d18992276006889c9573003455c479f801a1e7a3cec00d0f392aae0068aaaa0e7206c83951958c1a4ab28afc31b233541f6158907c9f5f01f47d750bd8fd2457a6b4c7e91ad13e963ff90bc9da30abc7d24e458a723912467c425119d01461308050992f0cec64b43fb810602141fd4bd58dba3b42175c19b05d6465245cc3bd0e061fd2175c19b24920bac94086d7146a45149629247237a00048f692a111722f544cf52a1939a4a84973cc0d13954a863048ed10c7606e40e18441088a29ec95088ec917346f4973899b117226aa950c50d25414b9e1848cc0a48f45144e88a2d21fe3782175c19b05d646564de89b5136226b4228899485d749240cd924705d646545065129886a2fe2175c19b146a4b1489489cd138a27444e78c0d13960bac58e89d485d71b9c4068a79152a480c1758801154216ac3b7871507ca3092894c19b228a44a479689ab256e3ca2796ca951e5a2a82894d1290ef6066c51a914517a944a60cd89a70f12287c51285ff0f8e45141509128a0cb20348328aa0a48f066c9235249833645149248a35137a26bc4d68995061228f2924c19b22b628d48a29247249228344e4899f061228ea924d24925be274a70fc6d51c3d492692489a925bf16749285249a28a2f54924519593d627248ca899ea59b202417d87150e2648f2924ccf71455491e4f191ed93b6275c788c9c308a226626c5c6090dba472c31e4d178f1230a23ecc7d91b82389a65cc9b9136a229e78889b0888f157c2a091ed0a7d0b3e1968d8a842b0b3c50d419b914e066c962881725ae08547e785911a7e441422385731f3a221465c44478c120baa10ac19b102e4b143d584471a7e0852223c8171bfa1b9c3ef844714f5085645391050336205c96288851f3a4b5c2b982150b2232e60008d16973b37f437387df14f61eac223c25904ba1d3423b8d3c842b205c3ef8cb90fc62bd4376850b028a1eb4223858b1a5a2e7426e84d5042a120268bc9af25be26d2530c9db138626647658966914f066c530880b100a0a1496292d7222e2a0c3d68303110a3cb45dc83e522a22254007809f1fce00a447880b706de229a175d2030dce22a2146d2ef24924bbc1a69247135e4ba44e1419ba59a0a34282819b258a157c2a0853f08b211547fb8d170c120bac3ba4d179a2e3494251824325cd4bc69698791000e491c4d752efa5de279a966c28d1be6066a924d2cd137d491e8d39247136a49244b652ef93aa26ac51789c125ea25e2974c3bb127a2782973c4b70c754b8e0e2922a9f0f06fc7c35291897e18ea146c28d1dba066a788cb1d13750b4e30486d50c760b4c788929112c626bc95fc9b5246244dc95dca6313294a468d380009e2320746bc829b1da711dc3a642d38aca0b4a58ec5bb1759153e05b854f163a3b4c162428d851a26fc51089f513a61e54788828d151a20443898c909e2328bc8888de096130dbc7884921a4261adc35f428da58a0a344908565161124861468321055a2c947f289210b110a361469291253f469c95f5291a34e0a3488292c5000246342b28ac2a31b469c8b4918d248e492678a91b513922c544cf52478b3a491a8c6c96d1e3625928b4c9db1386279c4cc8ed712cd3fb619c81fc9da706a4769428da58a2a345ed88110e2a1c4c2b288051fda20444028a8d0e261c549628fb922a22ee41f28f2d013e225400782a105193f664ed89c315de259a7dcc3210f593c461508b14984325bc51889889243163c53584b520123f642d9434d9372277c4e689a325ea25c20cdc19b258a20445468805222e1c543d6830318420ccc19e929107ae3c4400780131fce00441a68921111130860cd8811222e2a34648819b15da4aea5b8c3e521452b264bc84678b3a298a0cdd0f31592066c9368467141e276c4da8a1113921e441b88321133e3c548c68b15068225b2233c19b1592) (ReplayFast.packedGroup 6 0x43ae87589c88277127409d927ea31b0d7488887eca2872eb450a50eb963a273a823d2b913b53f5e659805b1aba3bb485187b7060216ec5854d17a2ae1f425e7d08119362712440c079026616242c784b51bda29ac2d9836902a2172c32584a3003208f2325c49f047201ca175c8110b062014576915907c2003c009888911321d245e740a78f7a1f0c517402385d6278c4f99145143e26f451a84f7208e28b487f87c30046192c3f6402385d6411c51689f3137a008c4d38d1721fe029c506914511021f0c4f18a1f06363e1c76387f1163a03341dc8a2505fe182436a8fd715ad22064f18a35143e451450b92a113e613dc3e18edf141a245c4a9859d0fda0f0c38188431102149c1348649089e13b2823cd1705d63afa7ebc1c50d3218fc7c3900d0882490275fc8151d7e445c69992b125053afe40a8805222e4ac268bc2eb137a345c4e88a2d0f860eec9254eb38dce18f47fe91b89a2f0bac01189a71a2e28ac695c80d116a29ec8238a789a2f0bac4f189bd13a23c7450648398c1220e2175c2eb160f20745834ccd8d362b2a583c69b15b50bae01182eb134627344dc89df14124b5c78e8a2085d7066c01182eb1362265489b89af136a1e5466689b5135e152c0cd85b50baa175c5838fe6999b385c4e08d5716361d860668ec685d7008c3b082ea996337844e44c9387c64242583c3e317462c6a3b0c19b0b6a1d848828b0725ae2f465e889aa960f385c6ab85b5160e2c6c0668c9300aa283a649cb1b064244143c090eb09ee033434d8ccd0f612c1e4cf89a9234e16747594761833617542eb876125ae4bdc55947618ec2066c2ea85d725ee357402d8abe8ec3267c4d491a725bd0bae0cd85b51386275c3ca82eb0a051d6e0f681c5193d0bae0cd85d70baa4bdc61041fd83fa2c92169d0912579008e16989bd13c6008c1758a830ec1008e16989bd0542278c4f9878905d6008c9798a2c80470a848a289f30eb6203c68b87c7004628923adc2a10f1228ac3de92ae85d70b4c4f18a0d137a0bac9238cf7145634cc38a880d25151d4e942806e8b43275458a89788a03272c58a896e85a70bac2da85010eb60b4c4dc85a11fae27343a98de114451d4e4dc8fd7139a277c2ea85d710160b9c93b89710ea63afc509475399ca34aa2d0d2d505a71d6c15f85f70bfe16845838fd70ea626dc4dd868f05a51d4e3ad85a1160e1d4c15f869b0002207419e829b1bb617940bb8da4960f16842fb82bf160e26dc5ce929f137d2c1e2d085f70eb61d4c15f8b07173a205c7ce8d38960f0afc0008cb1057e463464945a18bfe17542eb85a11026450c5838fd795aa3f5c8865143937632d47f34b07902617fc58383d510061c7c51388b117bd2c1e0078013002232cc3a48bde8b432c1c2eb85d523ae450c91885a11361450e40885f70ed2450c75f8a19140e167415f875324a1475e40885f5173a44343838fcf0dae475c4015143a5ee32e604f8895164e32ca583c5d70baa17dc2fa914313ba308491292f48a030bac28089df13de26e43c484f705422c1c511910525852c1e65c85d50bae204c17383d51006317413c832715a20bfc208841702962c1a65cc9b90b6a273465c8a23220a378265cc9cd1372277c97c8cb90f12485458c8a20a5f326e44e6836f0542277c58a8970a5ef0f8c97a450185d64bdc2804cb587aa32d297bc81d25ee44143ca91170bae395c85152f795064bdc89b89af136a48c453189631e870cfc2b28f42a5ef0afc54192f7234e20747ce8000a5ef17542eb8e57064e0f4c91b4e5787aa4bd2610c00f00263082280c5010e9e1d7c8828795136227141b78e57197249ba72bc9c51cae275a97ac811250532c62b280430d42391c2f2817502d632c272bcb1512d132e64058e5698430044478450185d6140461089bf102e4bd465c8e5712c532e64da89af1362270440b8c5b0b223f3c65c52f5937e17542eb8c9d1fcd4bce3e1906ea4e70dbc58a52258daa4572610c2eb244a1e2428085b5057e308400092731ace274c6f08a2ea4e71e2415f8c930002469640b8f9c992746945074c2185d614042ea85d7102230843478b9d0f5a0cb46494c2185d6140491290b31022175c2ea8c931842327404f4c2185420dbc6f78c2124cf0dbc1508b150f5e257a6f7c8111f39324e50789d312ee32cc1b78def0e2a324a912c50113ca270c5ce89dd102e1ebc7ce8980973b205c3478b9c9acf205c6b350b38d3615945ed45018f960afc28089b1135e48c494f85a1936a316c4b185d50bae20447f38715100609dc2d08ebf136d168634d8d670e8a42cc4be45018f060a843de85010b4230a4875c7cb21022c644e245a18b6a270c281cde113cd140628085d50bae140c40887071006168475f87bd19ee27247768a0721d61ebc13b86c3130e1a743a245a1857e46d41508cf725e9140e408870710061c1c67292731772499a280c7830f96140493785030f061f2c3de82bf248a22c42da8bad13cd140640892f30a024894281c7bd05421e0c61445018d1e1eb418187bd05421e0c4eb8501110a23ec45e89db126e0afc8da878312ce3e745ef89810b46168405785028a0314043b652f592da2c544e452f38f064ba63e5927aa55b0a540e18c968ec32834515859d06ee1d843c487d085d7066c4f189bd255a0baa5bdc4f316f54b663c480b90b3e))) (q (q (ReplayFast.packedGroup 6 0x352c35c86bb1dda0944099864b21c6143415e88811b7a05d455b40d18f2e008c01680af173a3c3407e89d303ea275437c89cf01a2075207ec797004602bc37b80fd150a17542eb8583058b016c6ae82b517ed07fe2da8a8481fb3c343cb8023005a02bc5ce91a703fe0b144d5868f0702167466287d10d8603f488342c58dee3dec7a486090daa387c0ea8d4b0d721aec55987a30c963b4428688a283ff1e5c011802d015e2e7437b8a2f06ba182436a8e1f1a961ae435d9047196507d62c18811222e2ffc730809e83e32ab4360918f10ed075e77e823c81fb182407e41af8f1228bc7c1897881fb18ec068c4351e71033e15a82f8815f3c3401680af132e27245ce89d30b3a314408b89648083010441a803e8163035c12140af805a03443b480d101623c34016834b015e17d40168f0d089a1e5408b861b173a13dc2a581ff0f122c841828055222225dc9468e2b019e107405b81850b3600fc07e886f03ea20841518bd8815f19bc1c081d71192241c4a18a11130e0c1408b896d016e3144057854f162a0b142d285a70c120a8c0d781f1141620ec4148652869703440588f0d005a1e5c01181ef0696113622685f5973a283a226c1170c361e5c5ce854b0f2a44449468e2b083a166c33c803f10ea223a1a5c79503ae0cac6d185650656368c2a4890711920e040f787890c361e5c4b69211209a0c1c62880af162a182c3068591054619e4474888b14ee20842da841c83af3ce421a81d50b3a0e043e587891a2d0346786802d0f2e008c6fe81d701a2160c4089117218a3bb20ebc5831022445c65985d719222a32068d0eb178a045c2c18811222e431444a40b1805a02c43b480b10c9a3c340168797004603441ad8a11130e1a3c5ce8305141e0e0408b8943120e23243ca84f721de25b476f80b718a22d642a782c50b4a169c2fa81af104e193c0eb8a4881a300b408b80d083ab1a3c41c40d19e1a13dc2a58789164202c4326802d23da2e743ca895700aa44444bb8e2b13221a3c06880cf0a4e107421a844d172620e488440b18f2e008c875802d022e1e5c011802d1bfa469c3268f0d21de2c84058896d141e1a3c2c18811060e0e0488b8b150a9e3bb414f876f069502c66fe80b112ee160c4088cfb222e033465983dd026617f2058c7950b3a2f1479c80b11246257c21a868f0b0620440ea8839222e25cc44a85ff0df6055c8ec464d805a37bc3268769933e26ac5ce8fbc8c9b00b408b8f0d0f1237bc01686970f2a13dc3cb802321de2c845ce92031286283c508896d07022d641838c51015e2c542a785910ed20a8c305860d0c9a193c60d88e903a6099488d80e1187d480e8f690ef0d2e015471580cd086a20e461f81d3221147b62ce8bc51a4625e2875c5831022445c55990c58bae0f844024f0d8f2e008c0168f0d13bd413661b832b2099168e0c185a30bd937f64058dfd240640ea786c7991e1a1bdc95a86090daa387c6a586b90d763084823c64b0a1a30da786c9db0f32279c5ce8eb9954e27923ccc5831022445c3cc8c211cc3175c4024d8982fe17c261fc2b5187d33d66368a36912f225c15e81351ea533ce099894b00f2175c46e928697ff0f7c1f0809e979f1594561c6a11585237624f8096912f1c7c11b91ed0c2a218624f86c08f330f7c934434b8bae2202016c797004600b411dc8170f323cda016c797004608ec016834b1336267c4d489ab0f6e2cdc55383b91e920ad424e85151f6604d46f68364869700b403e807b04761e5c011834b145e2794430912b093a1c245568ff32482164488d858d00ee04b430a927e90c327948888a2f00fa01ec882879700460ad4920859122361454786434b847648943db8bcf047648943db802d10c243ac3db807d00f61e5c0118345069627241c082b51936164488d851517fe282a28ac49d0e123464556807686971edc2ce90c50a9616743db851506962cda430c23b244a1edc01687970046277c4e19047093a1c2415a8aad1a3201dc4308fb2805b08ec3cb8023005a179470b817102ea05dc2fe4749857a36f477e8cf5015517f615a82fb19e60c0228ac7b71ef63b7c47b8933166e2a9c13883c4805b08ec3cb8023005a266c4cf89a913561edc59b8aa707721bdc7a482b50a22299c68c8896805b08ec2b9879700461d2451789e5143200b489582b5248234642c88a7711be43945338d89129500b64f28a0f13a627d48888e61144244143cb80232482164453b89e50b360ad42fb89f50a9613dc4ab891b11ba17f43b680550a4e0a94066844b104220dc1228eb911be439417d8303065a00b428a8e2aa483283c65c92ea8e9308ec91287b7179e490411d92250f6e1d24875c9cb21ee326a3a4c7b70f2e008c3a489cd249e326a3a4c7b721d627241c082b517fe282c68c8c9b0b2229dc3a4823921ca0dac5338d8982663622923c7f10fda0ee437b8a66a1d71edc2dd90eb1ef62cdc55383b90dee144453388ed056a3462920c23b244a1e5c01189d713be276c82382b51a321edc59b8aa707721bdc2888a6711e1346630a8d18a44b279c4ea92250eca2c9c65c8978a44b279c7ac8a1099730cb4175c5651a4108ee3cb80230b06204488b82eb0bae08ec559800f1842004401490b319710bae40885830ae620141f082eb196543ae8758f7b175a282a8ebcd2313e946e68888bad144d) (ReplayFast.packedGroup 6 0x2372016c02d0a0a28dc2e8855f23be15044088dc494df182c6684a37805a41540cd464d85260f3c326494f9fce42ec7a282e691cb4ad44ef48d591aa244c4a78a6e919b2334485894714dd218601e80390a8d20d606f832d106a39d223ad27b259d0dce1f39236869b0a4413ec1df043d066e13e802d06e6066c2e985cf06422c5429b8d20851b205c69f427d86e600b4472857304fa0d34146927b19f10a3634e828c869b09f44728373033616d40168817234a3a7c430918522ea3cc213ec8e50ae600b41b9819b0ba6173c51b827d19f211d4977834d162245d496992dd0b3a4bb213ec5d30b9e1a74195827d0f6128de40b86d71f9e1f8453d857504a6393435f83e700b635743b8830091cb00b41b9819b0ba61a3c5ce91a711ca0a3467c811725de4bc41a6428d967a0a32472c5050c12075436a8a370abe11046c848a58c1a320a43ad0d306d1111e30a849f1f161c2c7aa4373805a157c34d87b104762c8428282b51fc60c848298373088e10a47da845908aa00f487281a506c623946f6853d0b0e347c25184b11d29111e15a855f0a0a182c3068c7910ea111a1b9c2b5005a157c28283731a32111c8bd887590ea22925ffc74d0e8609e414e4bf78c1618344784bc58d8a26925b1c0e71ab922c687987d11b4222c436290f686e70aec1b94b5986722cc259ec341166111d62af850501be0cb45988b3d08ea150a58acb15157d2c464ed899f0f122c4259ed14101be0cb49389146964300b445cc55f11712c560368b1a962326d47a28a0895d72ef44be48619382279c4d582a1042909f629b8eb705fa0bfc3b882b705720f9c13e828510c201d255bc23d06cd25361958d7c91f3163c73f858891cb25340d083008853120c2148cae91730cac6c148a58b9e174c00890ec91370ad41ec8d0290eb04d4282887501ca0f640558365029e032a44cc5ab14f6099c44d41af835e2752447c261076d220606f8b3c90eb0ad477180df065a39d42e790e51f3520c62ac8830906b01b417e4799807200ec17e464d882e10440a5818e8a2b02dc47c44c5903a1a7458840fd877203f2016cb0700590b4e59480cd00a903f63db8b62816312748c7858c805b1e5c01180fd005a160c4089117218a428a016c0fd13d6275c16989f1005a27d40588ecd13d90d760e29112805b4b5c01642d3805a0d743cb80230ed20abc326876f05a64af207ec7970046145407e89df13b627843cc8b1d13cd03f601692d701fa14543cb8023098a160c4089117218a003c0088cb3002647bc7768ecd1131131601692d70a2a455c43a80fd110220d42628a111416261c3398eea90df16d45d644c5a2ae152c262886e90eb00b496b8515111621d44ef89db13ce4ad475c488b9022351a43ac02d25ae14547ce881122ae21d4440ca0914463b1c43bcd1d166d21d601680fd0a2a0cdc34e879700460abc43a82eb209a31b459f81b7038223a4226843f085e13cc24082051fd23bcc55f4875805a03f428a92d71f3a204434e8aeb0a9213148ab886f9f7e46e451744c5906a131450586c5141d1316882883509ee21bc71086c50d9e1b442ce85bb139e235445c84c50a4d21be8ab9105231a28ba41aca071436286488f8aa690430f745b945158f2e008c01687690a2a225c4088aed222e175c1624769855e185c11c88211ee21c24008813306d223947c84515805a03f43b4876f257a1da401680fd05a718543b792d70f2e008c1578515106a0f641694835905240a419b8615055e003c88d849d106a444c3c7805124321af41a88b1a906b20a400781350ede12742c784d920521a7419b8615055e20d429a82df0d6248643a38201157d20d6414800f026a12742c784d9223640a434e82af05b6014405591e10e8e0d441008fe890530f6c0708b1a8a2b441428a88d700ea01cc7eb48218e1608dc7b847698f2e008c3b4802c8f472a1c0314769855e193651b8d19114917d634785a790223ee22a7c5d7250d07f63748d6e81fb1e5c011802d016203f4157832107ba303c58d81fd0c1618341219219026a30e479d836a83fb00b43cb8023064207f461b40b1805a0d74058447980ba071c52d444d9f22018c096846c86973ecc46b40b18d1e1e5c01182af06423e1c226876f0c1602c41a581c5038e18c40228f9b0116090c23684791f223894279848086973e4c37484451a7902c634783211f0e1134305876f055e0d2c0e280b11f350d2e1a586e90d1e0c847c389591a7a030425f8d6d2355113619082af03ea30dc51b8f9b0a1600e21aec797004600b407ec2af01f90d2e19c81f083eb1a5c19b900c83e30abc7c88f9305be071c062806281fb18241908a371a321a3c36a8f871df24522068c6090dba3dd4057c641003618f2016c797004600b405789d7138a266c3c480d11bfa42044fa838103ea182444b80fd07c2428c2ea8ddd093a1c7440086e103e107d665e89f081fb225c0ae8cf321450346057899b138a27dc068908123ad03465ce802c815f00b43cb80231e1a02bc4e689a30f1203446fe8a21249e0e0407e8cbd143903f6304889701fa0f8417385d50e3a242424e88010d822ab482c887681fb225c0ae8cf305cd03464e68a23173a28849278d22815f00b43cb8023015e1bdc5ce80d101fa28442c18811151a445c2eb8eec81fb1bdc34786f91db2282c36a8e1f0c7a)) (q (ReplayFast.packedGroup 6 0xa440e281df043135b66268d6d1e223c744be908712c53c464c8908712ed35b64c3908712d92d1e4e68c4d062625c4843898a8d47270c3ce8313062a260484389668c5f32748ad821b0ba21134011837b146a1c545a38f5512220c0c8438d6d24f9113610d837b0c5e1a8c5128a0d13a2278c51587b91eb2269c2268c939d9a285a351c62f04360dec2e88a350d4627bc4f889c5210227d43dc8c9b133611345c6cc0d13d91a8e2e8821b06f628d438a8c93171a11346628bed0d464092662c9df181a2772226cb8d0bae175466281fd08f23ed42264c938c5e456c2e8821b06f628d42eb85d5168e3d544888303201e421c6b64b479e22276a351c2b503be40d2317c3df0d4640da10dc715043619ec8a0421b843634ac8628b470c5e2e3487c8c9324f628aa649cc9324f63b468119172971b1c541ef8135171a32841398f9109e61d1c02884b71f6538564f189c3130227941898b34843717548628b470c5e005c768821b03d60f8c15c8e1484372d1c38a829103c23c348a3821b08e20f8c624911d0e8d451e38a88a1039e0a1c12f87fd0e893b4600b83df026a0af40378ed110e92e461b78b90a237278c4e18999223627928a0c6071dc93c363468f0ca24b24444f2511d84aa090288dc30916691a8e53d85770d45445e307808ca2271ddc5e94131802e04c2459c8b30829442612b8746984b13c43a3413182623092876c79d23fa43ac60689a0a03f078c80f502da05a163a875cc0d113a25ba869c23d10a94316342837aa14f40948d041e587c6079415b8300a10f0ca4021834ca0b340948b74c4985223122826c07b093a38da615c3e31855411e0e18218a05b137421588f89bd30cec6f44f73837e3dca814c6070ee93ed67c88fb4895712ac25385ea9fef184430980749fd71a3410c4fe39646161c2c48497024e2de48164fd7863e0bea7e6c29703820882620c4eb188106f630681bd0c793ef66068a1c9f6b0aec008823322b20d8a7c5ca21181a28627c1c33520193dd6184879c978f174403e8465216a2f1a098c13111f13dc6181879c9eab39543ce4f498c22184c03946338c66006a7a2c8151de93cee25b87e4949b184452680128477184411d4d0183163402790ca25142e1b145154e059fee128c47c805f1c093c360f0866a9def0abc88e839504a20da2779c81102b13bae3868a8c9b6f0f8c8214bc79c6e2f1c7158db69dc7022c1804ed9860a257a6b6c5d50bae1ff491b81df05fe0be415c8dfe9a2f17542eb8012956f1dfc4f648df8d06237a536c1e3065632a46b548ed9a2e10ac68c48e9a10e247204bc02d011223a403d85d707c204cc8628f211dee202c2a782bb012d153e09983e10bae01e403d854f03ae142c15785891a5a29ac55b48e9811200b434188110b06445c46fc70d20391c8e19c8da88c5f1c8c03a84571c1508ee39084610cc9022601680890c5e1844309860f047604cc0bb8e9e847700b434181e7047600b4341862f0c1e184c3088771011235b42e788d7001e0f6453648d78c26184484588e90076235c478807511da237c55f8fea9adb179470b8d6d09c613642738135223619ac0eb8a6b03c60a747a780510e8d3b466f58ded22490416303876f08ba157c21485430f620414022462f805a18bc75cc68303cd3a7e03c8073057a075a73fcb4700211d26127823c8c5f022401686831d6e18bc5a3801102ee05d46a8462f805a02243418eb7047637f4674862f0e0a2ecc29a90e3025a39fc3a484571b0539fe2888e7f203918be01680890ff21a0c75b85111d3e360c007862f17193a7e3418eb7002e3a7a75bc4e309ce199274fc5e51d7634623a4c17502ee1d220ebc1d706d539fe38d82370d822e3424f803c998f09e413a86668c5f09ec13f86668a6b08c436d86ba811300b411d80890ede184c307862f026a29dc61e858f14d601f42478534987b04d46638a76811300b43418e7f168e022403d8c3c9a5b37b46968deb80be37aa73fc02d0d0637f4044870f1a2e19942c78461240d0226044802d0d060f6c28845358b6608f40a985349cc30cfc6d44e2b89c213746194cc79f9a331a6fec50b0a1a360a288cd1900da2a6c33340898476144401686830c5e022403d807d187b1c3c046462f8c22184c303862f11d223c446f8ecd1111022601686830112079e40e8ada811308ec016868301120aec5a381e700221c1409980979dfa0d941b5819d012e017c0a98d2c812f3fa41db40898476144401686830112360c2858c3d1bfa10ac04b858f0e2204b433385b304ea130c25d87469b0700ec01e8668987b161c2c481331a3210ac01e40898a2228dc6c1870516f2022461e812d22ee2be26fec23b14d600b434186690cca00ec3888c5d0a1608f40998ce91bda0d9a526c46114993716009801110c1364603e807b0a162f1c2c34d838a2228dc44f8013002200f445fd0a7117d079e33381e7033a497c80e4d7d9336352e53189689a3b27744f68a1b21f63a0a68cc66918ba199268bc4e109ba1992681c32b113533e60638368911f223c1b14cf390ea14d415d8074998b182c30680749907182c3068076971b0af45c64c6d853a093c12c8362987f097c0e74c398daa18246a54b11962218ec25b80629643142c8c78039243d2c560288368962318fc12f863a946f23740998511129601ca46ec07900f6) (ReplayFast.packedGroup 6 0x25640ae428985120fe20aec21b152a04dc0ae8a5b043609ac4308aa08477086c54287130436296c09b8fb30c5e3afc11d407f9fea01fa11dc13702ba141452d821b0a9e09aa09bc15d0a0a086c11d89091ff635fc09b845915ca255467542138dd61d1a09bc9090436057411d8ffb1afe0f4c460850514b22dc4962915b00f6296c68f880715ca14fc7fc907b01be0bbc2a4848f09aa120402281370b1229ac80485b30dea05441094137808a453c46581371e0e084e3a3821305ca43b2403cffb1afe141452c8b7100f613744034b7180f614142328bc7091e3fe2484c23b04361c4c54248f98c0e19ec33248c18476086c54a480799ea38da11dc15d0a0a296c10d880704760f94661475ba4ca259c2ab896c8477057410d8a5b0a0a201c0738ae510c208ec8ad875b1a2e11547e88f7105f52186282817302de40b45724807801e37123adc15d0a0a296c10d8c3d0eb6201411d88151b8a153e099854f003223e23adc3e122b2004c430423b84362a820aec23b0eb6057401187170c1e201c24e89090d821ea483f415d8eb608ec51a8a5b04362dc48ad88070e3a12740ae88011b9a0f4c8b38a590ede143482e8ddd11821cec3ce83031caa31d47194a59893a1c748268a590b1e29ac0958b791fb9230624e871d00f61b046e8927f0d6e14348e288c09907127430781871212383c3d48666984302b46ca48078476086c61083d3100d308610d8a5b04762dc48ad875b198637348a883e5196630840078eed0b3a49aa403c815100d2306460913292b3086c940475b8476296c10d8b710c5f0f740ae8a37058908ee11d821b217d175e38683f3902a200211dcb7114b6086c11d83f300462a1415a871304d6175c0998d2d1a55175e1578a2b144a278c506859d22b6296c13590e91a550fce5b8823b141a274451589e30b3a456c91c821b16e2426c11d8a0d13c6296c1f08c930e1a392211dc3f31fae086c11d92c512b22dc48ad8a3514b61e748a583030bae01ec3ad926d181a19d46418c4d139618bc4bf4c838cea0ab403d821b258a3f9c7c3918f19a2320c3178f9b01ae257a317c62f038a29ac804922a993b0304953475b8eb6272464e89ac8eb71e741848995134a267c8da859d1979175e8ad8a350f3a0c0c8bc8fe7204e0ab47c390350bae3c9417c875b05f540d61f28bb9001e1e62813c79d248a16744e48309133d3f9e8ad927a9adb0f947924b479412303450343f39fae086c11d92c512b22dc48ad8a3514b627d450789d314420fcc38988090f3a30346268451062628644bb89a913222d1c95380c119052d1e1568cd108f2463c11f81bf1f0e0bb40d3462f855a0c7480692a70ede2d1a1f9cb7113a6283c4fa895914b632cc1f28c4d08a225dc79289a8847725645b88fd722b628d452d821b047635b4386880907ca40747f3859d07e6272431789869fcf296c386821b10120f9480e917924f63e240f4918f1a16491270ac613123935b68ad929884772dc48ad8a3514b6086c4e9870d253220241f28cb304761e7418a8309062625dc4d489911eba35b48c4495996e23f5c8ad8a3513ae270c70a92c51fce1e7418a83090626259c4cc8981055a25627f3d27b13c925660e28f8312b203045fb4e159386276c8ad870d1f96259c7f3911b1c2a3d745b080d721153f9e3438e149faf2dc48ad8a3514b6086c54283dd056a1c4c162854f02660dac0ce8f71181d3ed60e286429a5704cc1f0836496e32a0c5b8821b20c92dc652d821b1f6a34ac5508a9516e13ed65508a95256534ae10d8a950436296c6958eed07ca2a827d9c3dd15413cb65508a9507ca3082695cd2b08a23cb27bcc25104793d660e2833505b9175e007805b0bad3c961568f249eab46f43ce4f4583c61aa2792c0db1fad3c4601a80311ef223fa1f9c1e307e53bd651a879c9c0b2fb447f4da7815a3d926b6c61303ba358a699c9af0aae26d268bc5050a92477c2a084551c09324e5158c931449296e10d8a5a968f453c2c44a5b8e2a4a9244bca5b0386018a3e3c60f08fd175e15682f9253a0c022eac66f17d917463e3811a843717542eb821b0ba2237c01647538cfa181c68c45d18bae175410d80111a2e003c7768c211a66174465982c51fce3c7404f83d3240a04722e8c21b0baa175c6998eed0ba2428c6958ab308a22a0c04f471f95662bcc87346a3861a24421dac66f1555086e10d83b5005a183c38f81eb1e4911360188856876b0ed410d871f1b2d0ed62e88a350436225c1da8023089a456c1bd8b470d4627244d689d3139a1d4c64eccf7132d1a8e2e88a35076a11348ad821b112e008c1bd8b470d46456c9364b478ba2086c44b802307c6277c8a586751302421c8488967113a26623a9caab181a1e7433a83031e211a8e55586751ad91136226821a876b174451a821b112e11348ad90270436183c38f83b50c1e24e44e189810c5f0c4c3ce444d8e3e20343a943b58ef6452c3378ee48437086c1da802d10263bd21dac21b1d7e17442268a3504360f545418715102a0a4c1bd915b1b4e1d147b882618822105c820839f04c2052c1da444d9e8a086e38a821b005a4bd44088683050209dc5aa866b08de2eba10dc5d104361134011862f13ae1dec64e926e8c5f086c2e8844d00460dec51a8c9d22b618bc351891117da0c0c5a38c0d0cea35b4788c9cb12fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33a07ec793055a23a407e8b1a99bf25dc5078c6b13a5336e6358978964b184c7a48ff700ee407229bc72306422fec21680971de60ab43418b950b2217445658fe5164a336c6738cdf0a6e174c6dc82fc99cf1a0c2c88321055a2fec216809715963f94592858891d3247404d88e899bf0ab41908e171aae3fa458d81e92592005c6ff4cdba0c616242c6853718cf137c10347338cca1ccc2424c0193d613dc4ed4bb18b8a3a0a579ccdb026e09f6579827d13ad2e367108a2e96ab27ec50186c513fd215e2cc87d28ba3174434183211f0d174630386830ba2005c75487530ba21ca442b4af384fa35ca3a9c6831f7117ee4b489eb18d627122e8c6831f72205c34186071b060acc3ba850d15e620447278ff3014a07d456585fb11f217443a986f710522c6c1dc8fed0fe628bc4ea8b8d132517ee34186071b0617ec5aa86630c0e41da2fdc8170d06181c6c182b30eea143457988111c9e3fcc05281f50c362b2c15f86451fda2e544148b1b08d60ee45d887f10f2627d44b489c513d6260c2fd89b0976328bc4ea8a1119be2e364bc928913812d563338d630e22003a3a9c8f90e1e1d4a579c6830c0e360c2848ce690fb0acc091919c90af181c3418d808ba323e438786070d0619a462e870d0dee2b2c50883211f7207a45fd87290c761104156832113d61e4c3cc8829180112f63df87c113fd12e6906806288f7071c031443fa29a28b221ecf5713c510b63d98a03141e164c4f243ff934227ec2de8a0686c30db47b142db8c1e0a3e3458a6c840f05d42ef4003905a21f427b8ead0a4e215c001843c83b34ab48d841139382174451441098c0e2d8451f83d11535040e220848081ff018c1338d6e80770cec02180ff16aa00ec3468d2d1dd2040c031829b21aa325c084805b0316043406081d908ae4b02084c4f319d61c3c2608746820700ec3468dc480772d5408980ff00760e8c081847b08e604248ee806282130e8c19d8109172e4a4c15988bb038212d479d410981820e8c08441c18ee21dcc219410986c2081c579410380762d540218109052a0a3c03181c10182040c45d82db087e319c240842d19a107061d180ff0676010c5cb8d9525260acc0c584ef1175042601d915f16aa325c0e080630676010c10f803b0746044c06081092582345c25c84ee85b70e8c25d84bd0fc900ee19d82db015a00ec15983ff05bd00ee34f803a95bf27944fa8a030b262b7a01dc33b05b602b40218b8d036e00ec57b44ef887e13bc009403b81fe0cec16d80ad1b2a062c5aa878d008600ec21f8bb100da13be22984ee976303fc58043ff85b602b407f833b1b2a0ffc5804b8d81fe0cec6ca82e5081a325a241c9e313e63d5c61a42db822615842b2854901fe2ec422482db254e2ddc24189f3171a27ba241d15b228a120c4f18a2b0f4a2832241c483198932be60689de89072d1c68e8e83181a16ec51142db82262ec4239833b008603040848483195e06dc16d803d08a6004c57b84b9840212e2657c29b192d2ec65d880c116aa0cec021869f0536087c64b819503b12ec607f833b1b2a2c0415683ff05bd2d5607f833b018a06346ca44b987a23402241c0ff00860cec086828f1a2e0b6c64b41d98676010c7e680630676010c14d84f318ea120421f803a822703fc19d8043022633d46f480c1031634ac6bf81d91762347c2418d1f1afe03fc6f4818b00860cec3468b551a5a004c65744838d3e3e9c24184b91f9a018a68fc0ff1bd2010c19d8113018235fc0c581d91a3e00f25d8c54508aa2ec26e2c1c1052a325a6bfc0ff00860cec08980c10d3e0cec021829b09e2087c64b8485032a114c01d4d2b808634ac34f8e469a5703fc6f4818b00860cec08980c10bbe07648f48043067603fc6f4818b03b2177c6958d7e83b306dc0ec80109aff010c19d80ff0226030401d8bf09a57177c28385428bbf177c09b85e49a3f1f5c0094cf5867603140c68dc681ff1a7c07f4cd784fa34ac28d427d89f213dc4f44103836e0ac41d190f481ff036c081833b008603fc67a827d1aba114c06b8cd684fb0cec021827c81ff040c19d80430182031407f8d7f2432347c24184531aba09f6147827c9aff006466b4d1fa43210fc1cf8063052a347a696c1e1051e087a675c45b09df13bc240410382060cec021829b0d3e325c68f839f036e035c01c843f00861a7c2798ceb090134ae3d985931405347e10f82f7081d345e03e8079051e087c036840e99eb0cec0218dc7090a120c0c684b90f1b0e7c3c6806299d70cec021829b043e0ab462f80d703be35742298cd78072330e0db81db043932f63038cd684f3324c31d827908ee1d0a649ced30c7530f640b8008962713e45024ad5874620643f042159356270410a89d506de0a842d0c5a113cd08564d589c10542206456a802d13ce2c4c10a4bc78b3231425b8c6091c2219040e381bf1fde12d4031484f909e452a5aac6070d023462572c6db1c021d1252dc1c70c791c7e6ae805b0e3d29663408ef892b31b2c366883a92130f7440248cb92fe0c5c4b248c186062cd2430c4350cde190a403c6750f3d1bae0c592788c5f1c5493e454f88de19aa247ca6312c90fe62a48b54843713dc2e84137843604dc775802c84773f444468457200105768e2924c826f04dc50689e302ba28ac2ce823b137a456c75f923e82bb) (q (ReplayFast.packedGroup 6 0x38de0c285591c03393c2f64d678b26281210ac9e7065635ec57982151f3a279c40c83371af6359c727808d0335359e19b8d7b13ee28442a5881913aa02340168a050b262f3c66d4215842a00b46b38a051422164c70042159b52284404691d30b262814044821494a7294c8314e339016276c2dc89e69c43025c8d285ac9c2f43bc4b0899f18d6265a1ffc3ff12dd38464ce89f914c625aa700ca0509f2474a60fc3e107be003a5afcb5f100a410c591c5db001d2be61b2913114ef051c031464b964629dc03945cb87023d8a260c2ad06423e6c03c817303da3fa2080cf87055a307c0c78f9b0202327a0c7c607175618f42608f7c829305240c745258a162be2286c239227910863048e1f0daa30e429a86b90d76003c871864b0a1a29dc29281510b950f561eb83d5084135566aa8a2a94e7150c539853e8eb71d6c8ff4dff8c0e19fc6ef4de984be072a6efceb71a312ad63b98ab49b23183c25b8fb11b21377651792590f9937462dc89da9b9b0f2c0074b9780762e5a6e3cebb0cda34c40364b9787460cbc40d8b9722be206c84b8b86972f0acc5cb82dd0186097c03184c3170d3716286850b00e5368622e85469a6305dc69840778d0e0a6c10c4075a1624262039c07300ee01d40074d918d56199268fc70500be1b643a384b11a3d049e093858c9b07078c3438d2a9aff1e247504d738e221c3c0074d718c1e1c3c40a8d0912a2357626f91a320b6061a696c45b1c5934ae3078e989a3f183c6a94d1794563a1c5164cf990262b6a659c5951e9531e618f8e7498ab363c4e44c478eee46825e4c55d0f392bde3738ad89567270c2ab89c894bb275409b89c6929f0f8c1f2901f001d064e0218e8b01be31540b5819291e313d43b648d7929a1a5c7a2860714da0ad439487711ae20adc4d686970c7a18ec0e18423084a3fbc51f802d139e27344e386f90f2248ec2dc89c8917f1fb413887f0917715442f648af8c121b743ef863b115312fc454450187ca003a236c2c70a0225fa163c2bf0ae60dbc163846d24ce38e2280c2bf139606cc955446d8a02277212ac2af07320da4236805d00c209542d78b8e912b0c8416f486d85ba0b7c2678cf882bb205c0ae460594ba18ea0aec605012e0572302c3990fc21f8c2618799055e0054302885900c63bec04e90108c0b01740a8860482bb0e643f087e309861e6415788af04aa018c0ae8151032e18123fac6950c751fce3fa87590fe51e6615783990fc21f8c56782670de6051c8e281bf08d90e1e784802884d716e46f040378cee3052008c6cd070e3682007c03721ce00a4135886d002600440078799013e22ec6238ab28f3300dc873802904d60c4c014826b10da004c008800f1ed61e72255c4ab0a2d1086210803721ce00a413586750f311c7e36e8609179100de0098011001e23c4014826b006e027c0f7886d0e3e0c2451e488987324b8a01bc02904d610844368037005209ac210886d0f39219627c8a628f3321b48a54421805209ac0098011001e1df445d8ab285cf00a4135886d05cd0dce1e982fe807b190c3d682d50fc100a66ae80130022016c0078abf156600a440e8edd11121e1c56d84c50d06357402d832705fe0f4c5948abf129d00a604f8d5d00b62afc55980130022003c4788029217600f440b8cb31ef63bb201ec03d1a7e428a01ec0110026003c478802906e622546ae805b157e2acc01e84210d0622fc3b88eed11ae0c041f38c5b0b223cda210c0110026003c4788421016e1e244368c34884300b421080110026003c47885931dd900a66ae805b157e2acc04f8373112a004c008800f1022403c014927310c90dce19690b3002600440078799056a0dca436c0110026003c478886d2146152c776486d80261524007801110da31e43b98eed0ab220d444a486d84d60044009800f11e2155c77642e78eee2cd401b8d17013d00de8a5866f0606004c008800f006e016c68f82e70cea2bdc4364d1f8606004c008800f006e016c68f90d510d9347e009800f188e43245594d17966a0c4c184871e9a071b9c53c4cf59036377a675c3370119337e4f3859d145d3196156900c953f037406c8e7f007129ce29e81751a31251605a851a90f33af443c80dd211d246651f846303c61a043038d631e8a3eac6c182b71aa23ea45b145fb87461b9c632453780a2054c30a84bf084a2a7c031453189b236421a5c62b06950d5e09b89c713fe1c1c6cb4353927e04dc4ad40fd86420232067c60f19d102360678bfb1de6023488886831596174429b80fd06a643cc29885bb06ad14c65fd8ef3011a44443418acb0ba214dc07e90f321090d4e879835281fb02345fd8ef3123214dc2e880971c9e03f42fd8531141d17ee7f890f30bf61f34414ca2f0b72280a2fdcb8d0b722d52298c5d1140e246429b80fd1292282a07ec6831766183c2988ce8811b1a0c5658537123202342a480cf0e4617ea067c55f1231023639185d117f643cc34189190a9214dc5658cdf019e272458c89b51de628442e88a0717f643cc341853714e625243618a0b113e183c382894510520232067c6831596174429b8ef317f624642a490f3019e25944ea89c30f2603b2067c6831596174429b8ef317f624642a48cdf21e60ab42f6818512f22c644b180cf01fa42640f190631a060f6c673d0211ab9033e30981e91952) (ReplayFast.packedGroup 6 0x383c5168a01087a122416d42559d5230da011c09b038e071402b877b0c6e18c40118a1f04aa1c1444a425580ae1dec37385fb038e18dc3cc863113a206fc02b877b145a28343a78d0b1bfa109c50080730152095413589bc8047015c3bd86e70bf6026c0e386370f3228b43188645055a23c452a8a7b1a0a2e3c0114a5580ae1dec5128a0d0dbe2802478c6310c6e071c0e286e7112a1c244788d8b119e2482478c2ad07322e3c9308365097e29da44ac5fb0dce366c35c8af114f6233c03e84f110fb0a743a342b385620acc039409b80ae026c15686e7187a002421a86910fb20b7417187e5063e02b42c8875b0a310ea65c791f481371b9c348864280af015c8de82ad00ae1e5c87c8691013509e606285028137015c3cb90f9233e1b9c43e80570f2e43e48cf91bd01361ccc31d879913ce276c13c89af171e29ec25f89d900c6051c59683b916d509e602b919f138646f43cb90f90e661e644f3863d037e18ec1a283bb04f2362c49081fd08821284270807d1f1d09e613c91c6813721f402b879721f2467c8de809b0752279c3ccca7f14f2203471384bf0976190c0e28bfe8a070c7c16f43a984f2277c02b879721f218244f086f91386467c8de874f07522e3c28143a993b609e44ef89e10df21e6204dc0570f2e43e43048bf70ede21f44e1919f237a018402e81c707522bc417180c1013a026c4b388f1112a279a478c1370b5d22564ed8591175216bc2da85bb205a373a43ec0570f2e43e48cf85fb23791e6602b919f0ea229ec67189d88ea71e6436e8f33159e00240a98b708187030c03947338de6296a13cc057237a0ab44ed879721f2181c33d919f0dce18f40df863b08f22bdc759844101fe3ff44ec807301860b7c18f804504f20ab406182df063e38b43348d7305e221f475485670e661f8213cc44908ba33b44eb405793c6015c13c91a70ba243ca13cc9e300ae1a0c40b8adb00ae278c5fd8f61102e1a0c3a985730c0e1b9c64982790c7a095c108829c8ea7278c02b88170ea521666e889d880af015c4f147878abe32da0aec4e70bbd015e01689d913be05744f0878700ae2d4c65b85728feb16d440040578a921fd401689d90aca157c34d89db008a275c2db8fb915b615cc8d386e710b2279c53c92f71e5a29fc7ea81530c1616bc71284f300ad21664ed8967138606148d385730dce1fa42f8916909d626bc79f8bfe8feb1fd487985730d3a205c61d47f5929a00b44ec89df02ba27843c3c81113ce276c36fc5b91759179613589da82bb05742f291a721e61b7c1cf8f91135e1a544e1874f0f0e37cc3d685d1102200b44f38e4f1bc11e1e2f28321234d1c7e23d82dc8dbf17948d3815d21e61b7c0e380630c1206fc36a81d50dca110403980c311291c6e75487748dcb0abc1598fef084a01ca371c6090daa3a0236fc5e51822469a2f2c81702ba17942b98e270fc23ccc42c86e502a215cc7ce83211c11179630486dd159e1f7c0a9806304ba3a02281cf29135d0b2655284bf0e3d057628182c902ba1dbc3048573234a4af20aec50300be01842f285730dc6057436f8921102e2a9236fc50300be01842f285730dbe0cdc5e78ab519a11b7e164850300be01842f285730d360c845ca85651781179634a80fe8a0743cc36f8609088a1fd216dc5b90ad90b2630782c921e61b7c33e8d6e8593183c37185030cfa366c31d863d0e3612cc25f86bf05921f941aa82db1209140e371874f0ae6057456a89af13860b2424b8aa513b2202c719850285931b8c56a89c302ba26bc307874f0ea21ae437b871719ba279a161ccf310ea068c15ec2bd00e5088e2718175001d028e3438d8303c63c4c1618f6b187e0cac1948a2d12f200341118301019a0b243b7908b01ca038405189f7211e155433584490a5613fc502902d09c61792164c2c30602033451686690cce11246b980e713ee15544fb8a2d001a2bcc29542239e260b0c7b58c3f064627541958a2d0606286c4d587871b0628a42fc81e30d0e0ee469486690cce358c2888d6113824614150836f11e2295416481a9015a46dc11181a691e30a8400688f09a533c4c1618f6b187e0cac516832313aa0ca44bc8303143626ac3c381e30ede184c6948d730c6a3d6c4fb4d29a36e0f6c05689c1054234a261fc1e30d0e35ac83181731952423c30981e30d0e19ac810800f05220d347f58471187e1d1a7b5cf130586078c343831d1eba42640468173195228b4905908f211619ac07280d713ee25e47b5845b00e93dae4ea8f5b9f962842789c68703c618447894f57865242da79dcbbf145d3c26304863b0c7a248448288cf09c21aea77dc019002a4b0432d863c9beb1c24385800e9bcb3aa481447278daa1b5c38587090e0a1c1c393800e90af0abc1b447278e521c9c37b86c307720f441ed8f091df637948c18fb910ae1e444e68df51345215e0168e0d13aa27044f38a0506e2215a6f2c3b90dee0f6c77d8de507b6383437b83b90fde27026f2c3db07721b0c37b87270e520f4477d8f09258e0f6c70686f71bc93bee5179193217a3bea784c39d1f7240aa77dc7ef145d3be621687cc9de713e44f24eed8ce24682774c76f1da71aec27086be9bc71c646f14ebf8ede141c28286bb0d8212dc250486d855e0c844364ea98a12141c0394ea186462ca274cc3d91eb538e603d807d07cd))) (q (q (ReplayFast.packedGroup 6 0x10362c985ee8807033467d43ff824a36f41b281730a8907760ee8ac687f327543c989c4874f183c1be87171a1205dc6ae85de85d32d3c20c42c7938617944d7421180c201742d79072807b1a6c01e41a7881a062c6fa918a8137008c8e6403d8422205c01e8af501363cdc82487e306da0e9c8d287ad0f560c0c2af8565034e0b1c3c9899b136227ac4b48ed713890b1e3f4828d132a26bc7298d0d12c50a360118000847f01ec03c8724834f469440b809b20921eb401e8af50fc60e9c3d585650abe1524181836d1e6e1bbc36b86c304220a3409b862f053a0ffc0d3865d01c20f943958aa10b6a11b411f89651392265c4e185bd138d08fe11f854f137108fe11f847713450a364d5823b0b4108fe15082c6820f271c1dd89b2815702ac039409b807a1bbc40b809b0e5a041c40187ad080609dc7ce829c820f205c7ce810682271f141744107822600f43778a7b051a09f404d872d15ea05440a38591102e05647b080fd07f20c9c14e8275198e19ac3b787710c222c9422480ab020e03343aa852b1336275c6a589ea8137205c3d6832b0135038640181771001026e04d88170f5615243d68211007a038411f8d4307fe42cc237865d801e177c38a8a8c88df1fa436b830315ea05340a380510d8611bc53883e51542200c2da872b24a6153c236c9a108da26da2a7c47715d6265223bc04515e6008c968846d134a25ec3398bdd0892208c70c446d854211b2237c3d708290ffe6ed8a9485db051c46d8365034608f211fc0e1022700f4108809b102e1eac3778a7b0b221b0c56d88850abe393c70b8113047e2ef44c1895f130e316c4c0423f93be28244b88c5b13dd05e6531897082270ffc4ee40e1902e1eac2af81130ebe0a7c01e86d70dde29ec0288af5028e205c3d684770812026c10881d10f5605440a686ed034e393c2ee823b05da1e6422b846f0e962ebc6b986630cba08fc070817885db0ee4176854f0dee1fda11dc9c1054226aa089c03d0dae1bbc0288af5028e205c3d68477110a026c3d58151029a29ec10885910dda157c08981a78c5e1c3467f8b9b001e05dc401411384fa10240e88e4f0bba1b943aa81130f32115c237846b0e962ebc6b9865d0cc608fc0bc823b01c3069c01cc0e100711e6679587991c5a19ac705876f164a0bc405547998e5635cc80081791f6e0bc4334411380460ee4176854f0dee044a3aac75514221e4c4f547559ce647443c98d7c82271fdc08946e59cc634e22a7c54f0e9511de15a836507b60da47a782ed1ae606943334409a09e26ec3e489fe868f2c4c4f342e980461db2098c29f0ed900f609888170fbe1f840a987ad0f5610240318aaf04b21d34237803d026e066c33482e90eea30c46fe4131902e1f7c3f081530ede1eac20480631c4e2abc81d82590e9a1d146ec8fbb08de00f409b819b176635cc3888f49068e04c2204c8170f5a054c03092e1097610245ff8e211a8e0eb2108c8170d1e1b9c23b87ad0fbe1f840a982590812018c25f84bb1a7a08445ff464d91521f7a23bc6e70d1e205c3a687ab0fbe1f84970815300c611dc12e8d3c8c5b157c344845d149e139c53945b1902624b2298c80507ae003a1cdc073001e3924220929a83fb0ab45f880df18be36e206bc0790c9901be34881fc803725ec187895f0efa3954181800d0036261406b897d000220541e9806f130618bc32a8be480df0f4c4c3852302be2644665806f0dc9035e4c38e55078e0c0c4bd830f12be0ad473a89830aa2006c4c2800d0c5a41aa00dc97b061e257c3be8e550606003409b800112fa0ad41e3801b01ae0bea00dc987026e264c72a800d12f61df4000897d078e0c0c187895f056a39d44c185bb0aa20e6c3aa90a506c604b409988950b62263446392570f320a64116800f1ae648145908a4d003614c43a348c7826e264c5d6898a912b0f1c15a913116f22e2c4c48799181a262a3ccd25705f207a411e4755930e04dc4c98e55001a25ec3be800112fa0db41c9875513211e264c686c513111d563db8f1f13010e6e09b89931caa00344bd877d000225f42c8839b13221edc5f18e55001a25ec3be8137000225f415a83c70eaa0c0c187895f1cea260c4c390a506c615ec4828789097e2604693866f0c8640948018c368f133954006897b0efa04dc000897d078e0ad4852812d0b22261c4c98303061e257c73a89830b76154403182991d8a103a3aac4c300a22be21cdc81b073516c62d8862b24091d4e0ae88028e9f0a4c86b46e59b2e1c343898207118d18de1d182ad22710ac615886e48c5b03346644605999e339469a800e887b266c73685bb026e26aa1d4c4430c810b6e06b82430c0a01ca02bc1770bbd008e02b87850ef6008c50b90f30ae61a6c3c2877b142e026e40b8fb88047008c02b8781141e469c3bd8a2b0ba200b43478edd172a045c4e985490abe25dc0c28ade8047008c02b877b0f12269c8d286e700ae1dec3c489a7102e1a3c04d8d3d0c761834602409b888a015c3c4877b134e205c5ce86e7007b1f7c74287e080471b9c01188170d1e30f401e40238dce015c3bd8023013632f450f409b80ae1dec04d802305b628942fd89d1038e1b9c3a786370c5a1e64516843d0df229ec1d4463780461b9c348863a887b015c3bd8a5514590b6e02b877b141a1d543a886090ea620e4406867b06f6) (ReplayFast.packedGroup 6 0x100666f878907fa42c466e82ad18be35cc36184050d0a30921fec789055a337c66e83030d8634341cd8bf11ce206542008bf1073639c40ca8ceb01be0ab469483fd05b934a639881909a1b34346948f21204a34e469e912e9a871b145054d3d9a1a34a4790854d1a6917362e68fc89a7327c436289ec9a53337c7a18cdc8f13343466e8cdf0f1234a45e24d3593c21b144ee4d29861a3d0c7904d0d99be33747a18ed11e4134161e783d1001d33ce15691e699d742c41cd4ce3819a27d450791651991337e66e830319c6264466f89d299c73374181878919c6337c4e54ce38f12337418186c5139e337e18982eb1e41337666e8789199e0c446448cdd199e1e2418b8b071e412f165e289a099bb26444bb83171e420c2c4d48311199a274a667c9730d8a25ba663c68509e21d0a496c8150e1a24b265bc9e7196b04745084c9d993a05b400a4c9da46605b409c4bf38bd617b42548bf2992732a417c4c838d020dea11ac23501c930ee6958ae50f5117262e483bf0fe10e9e91383a692c7490c4df405789be015a23bcc8312c611dc341881d064e1ed24b1c4770d0626bc61d85650abe26d44b19137192626b456592ba990700f461e89bf004630ec6418476992700f461e89bf004630ec23b83e9190703f49224abf86420ab40f482f9157e31e60b980e898d306540e44c3b807a48c25fdc5c11b112936344850508e911de4d7802d136611dc4e08cb912c629344da85930b722c1c61d4a4d9972258c4d78559136911de01e847722fa15942af89af0d362b2c526447788ee204479a4477807a0c844df802d136626bc2cc847688132fec2044c3d937e029c09b8e02987731ac4d64871807e21c42764c2d8cee452a540c29b102a0f4c5bb8c191502059c84f4c1987a60c8c2084c17981a26da602c10909a52fee09b918497ef30344dc4be5865215840c94bdd8c22184c90c4bcd8072048c05548b1a25622c25dac5530be12ea62ac91c8890728d4241434b826e0d2a59fc70519052c2615992c880231e0c00847178e2e445a440c2b71101234e0978e9e84f30ab413c488d8f26234a0cdc13703351cb609b91548bc31df49244545856a3a621cdc2ad18f10ae638b8c6882532234064c2b7019101ce09480728247048c039412f825e01ca072c0e500e502fe05f8072818303040394135826a01ca054c0a900e502860508072813b027403940c9857201ca052c0a500e502460488072802f005c0644139802e04e200ac015027103a600a80e884870ab4088839b0bb61764036824287370ab4088839b0a0e090e17d8c2d04863342284c9bd163228aa283c3e500d90e6e1708c87055a044403d807d08b2255485a839b167e07140f642e1855a044463c80df17e20f941f18bcd05ea42842f081ed193a01ca088c7730a123aa4283872d05fa0bec0f292c122a20bd40888ab5032311642b0854482233aa43b9872d05fa0bec17083e50a120f4c0ed8df301920644584856102212c2609b8b091402278c4d38a0d0b7a25d2584c75b0e560ebe011879c85c31dcc39682fb0a120f7417e8ea903ca0bd48a883d30772141c96081db00460b8416e8df308b215142a485610e561e7458442e18ee61cb417e8ea903ca0bd417d915107ba0f4c28485072582053c1708a95075d2c264d389bd13a2116450685451d9615844ba472d9d5214243b9813701ce1cb41ee8c0f033a405c6c9472d8e5a3aa406f8c8701ce142406f8e45161242544044b099d520ee41e99151161225844b2830912ce466c4b64b099612343c4cb83151657466c4cf4b099332270c1848a95172d1cb62998ea901be321c5958e4501ce008c28385090ee625d44f189a70e5a26f405b8b0913a2332c1e98a2b16e63064185898e8e5b04dc1ee8bb50e5908660dc86990431153e2a285430bb617642a74b9d9406283c2db89f48e3b008c28b4029902632d440088050e3a0f5c0144b9b941e274c0c2897695a3204c5684b9793ca3f644d74b7199be28425a7cc2d16e601ca095c12b00e52c967c380c305bd029e0538e0d137d2c861818ca69627053420a4af9929642a45564aeb857a228a570c30923352b6e24e90e4857b0aec15e4ad5862e1e7212dc76b0eae155c28d408f8726023c3f084c3082610440a6825b00c52b1e1d18b970fc12ade3b882fd03423e6a54dc2db1f352a3619f85650d121ed206cc0d9211520d619680df0a7a1dcc5708ea88a7b0cb42b18e8b1486119429e8177151a1dc441a453d985a14f2546c563148611947458177106a2a6c15b82b91b8d29de1888e928a7b3aec29e8d508a2305dc288410588ba04146188ea908e929565048a4f982e28424c6cab713e918b66b9866a811300b404483411b5111d63168b5a811313144c6803d026e02240118474949b4afc4b1498d99d600b2478c32b1e99236e0f1866a918f118c70548a98b7617c2411c823026e025c8c24895939e1efc4ea4823807a198a40bc3e1001d198e7118663144d12f625e8a290f8a28123d5c00f01ba15123ccc7b319351d5614c82531d551cb61b5901506c50a3e3b9876f051d1cae39589651db22582395c72b06160c1c4bf472b932e0c444bd46e58bb23c622d0c5a112ed198e3e28a02891f270c24789c88bcb270c4b28f2f132d16865078a6313c9153e75482351d7d11de011846f9c064912236cd6713cd)) (q (ReplayFast.packedGroup 6 0x1f4467446d8c122f5436e89210c76233c222844100fa1adc2504347868e11b44d587d513aa174401e869514222dc4016811706422e544bc8df30a922b260c28e0088db00f464689d522fa3d0c82a854912f227dc4f38b7118950d1e63589ab18e60d1c01e8a2e868f279c508802d08da1f2c5c68c9b13aa0d1c7a18ac898e731ac4d58c7313aa323601e8a2f16e22e3464d4c7398e6322640e8ec298e73d0c63589ab142225e401e8a2f13ce2bcc2334c6b81fa31ac4ea8a11064231cc690910b005a11b42b28e4f19b531ce190855f1a4131ae82a8f4313ee28444bc8553220a31ac58d80cd005a4372635c33307a231cc7cc8c6a98e70ab419985858b0a0bf2635c0e916112e365c68e0c957f2c6423b40a186420ab455f80a098c7245428644a18d761afc27084a097ff0d8c1ed83d9001d2f1603084c317fd2e3604b8ff096432cdc4f44ab7866e368a548c02325d129761038300943b253c84c4a15818202aa4a4c5b70be118fe31f81951cf9238622e866a910f0ccc7c2481788922c823daca7512391b166c78a068d17271c2ca89d28cbb0ad406f8e751f362adc11c90e5032242a426f86c08c6b19f473246038e0a1aea2f9c61b1c7a19c46c18a228b6316c443a85890b1a137c00745b182662a4229fc5b70b762972029c0610de2014a06ecebd0ac203746ff853e89db02a46114453850a476a050c775123a2ad405090711f2d10162cc8b1888031a2c5b043d58c2203921c3c71305cf205c40242938b2a2522020c7cb05263c840208cb9199d01060208d350ab21012020cd350f960a4c790804119120b9c5c68635005a2d542cc84050b7231aa173c7cb05263c8431a802d16aa166441180411912326c3e582931e42204434d8fb917890a4e31a87cb0eee358c17380410f960a4c5c6813716aa10142ca877707ba3532173c3d5008232243e58293171a04dc5aa84050b2a198c64d8bc5070e333c19a80430d3e421c66182ad1e4a0b9c17d84f12312114c24243d5808232243e58293171a04dc5aa84050b2a198c64d8bc5070e333c19a869f0d860f542b084011a6a34e42ef85b502ba13c478e87430d8a1ff41578e1b05f510060208c890f960a4c5c6813716aa10142ca866319362f1419a8d351e3a1b1415683dd25990f560208c890f960a4c5c6813716aa16543318c9b178a0e1c6b68cce870f01048898c88867f0efc44342939a6a0a4c2ab8404852701046448d35189a333c31a87cb225e2cd4337902506060c240218bc5198610141f58d3901eb1584754819280831f2c0208f21199a10143e580411e4203d45c68bc51a6a18d440e8cf708ee16c42c183cd191a1c4c1c3865d040e06060b885fc81eb1f2c0208f21080a1a6c50e87910f9601047908635005a2d5469a80f5103a208c36187ed0dee1d0c2758c630a9215643da833f199d03d620287cb00823c8407a8b8d103a16ec69f8d3881eb10143e5813716aa0104790881d0b6e0e1c69c40418c6a0f54812866f080234e450e832319ba2cd40c590eb178a01046828cf32122039c1734041999e28741ea8671142a18d4812829b0cea19bc2008d390526441c3e584050eee003465386c300fa131c27887471a6a43dc2768181016a24a412d851b0a322d5430184f50082343406680f489db28741ea867121ee34d450a89470526441c202877711c2329c4ac887309da03cc006825b0a32180c01f44ed994e238450e83d50ce228543668947104e220c27690f70be610120c5c3230ac2010c440908718e63aa40c58e8b1c8e003a66ecd4308090f561ea840488031f2c2028551225e1f2c1498b8d08022874612c67122850a4e40a84050c6a1b0c1498c2507ab496c69a42938526205450e84f107aa2012149c4050f9604dc5aa8595102a18d43618d6709d635ac69c8b2305261c543a2869f19b935ae2da85510bd5359e20287cb102a18d43618c2523e22c8c69c8551225d2c8e2ec8b229ac70ff48534d5d86f61d0a50ec6351439352e1fe91a0870f395c37283869a8f025c23b4d438aae34d2362c9bb0d8a26da653c6cf0d96285226ec4e309ba161a590c7931b59236e61980e505ee184433648c78d0e236a31acca7118e34e43e5863507fa374c20287cb16423c82653c8c71a721f2c31a83fd199e350c6538f209a87231c69c840501fa2f1428a8d349643154459a48c78d0a11746188b2101ce231a590c7cb0c6a1a1422e8c311d520ff42a18d350abe101408e8f208c6b1b0c3e581e3025218d45908d3901ce431c22e83010ede34c2590c7cb0d8611c41958f2106522c84667463588e20c8c19581e320421a140078d7305221d1431a881f0bbe412a238c1e3204204a43428d6b20c605cc0078d7304ee0d3478684710e8d34f68d991969a53174c2e7800e9a1b04dc39284e50b9e151a66fc7451bb21c9250eca130d8a2872571c78315c533763e583fd11bf409462343e58d0620446db870d1dd62c3c3a183e509b2237a612c66f1daa4092463cd73118e0392522c3291849036652285430a7e037406c8dde948b1dbc5228ea8953f118c2328a9e984b037c529906308c603223c4c29b0e8d10166a18a068803148c2dd840487fb0c0c66e8cdf0f120ab41fe8c5f1ae61004580925705f2003c0f491890c2234b2200c3fd19ba337c3c482ad18be35cc36190b10802331a202cd4321f5) (ReplayFast.packedGroup 6 0x8ae3448952842b0124025806500ce01a4023867f10d623320d7c60f0cda427417e40cb8c1e196c0f481eb0182003c24d86b8815f023451680af0c12183c50d8a23019625e43148a108197023451680af0c12286c2f986170ee21dbc11583470e4e18ac0658fdb09b902be1158347011a28b43bb81af015e286c2f9914b011a1cb451640af837202ba0d7c35f13560d1c0468a2d0eee06bc10a8979061e1bcc8d042158e4e0d1c6e28f77045618ac10a89f7019234148094215835e0d1c0468a2d0eee0854379c5f30de6286a10ac523011a213c51641af868e06bc49084970e4e37147bb835f135608ac315808d145a1ddc14d821500ba070c12e8c8d1436003c2f991bb1a022a3c8d042159b8a26ac1a387270c56018c095821514fa25e40649189015529f60468a2d1a1e279a10ac08d145a02fc10a89e686bf08ac1a3808d145a360c56c8a23143619c41af422b93260d1c0468a2d1506183c38286bb045626ac4828a7d0cde18f471e422b9506183c1a387050d72125c35d8dd50e4e18ac1cf8a9b05323ac41158dc5001e46ec7f1816b0636103a54dca830c1e0d1c38286bb0e4e18ac0468a2d21c62a6c1af80c30cde38f40cb863c95371c1430786b9092e0e7c31582b31f410d7e046835f14592a0e0468a2d1326288c33a835f8eee0d7c8a54a5b8c12296a53ec77723e529ee1568fa08e4f005c50d808d145a17cc3e5835f225d132e3078f0e8797132c2f6435f93ce023486c8a2c868f1b5450d808d145a17cc3e58a7a819727dc04680cb145906be15a81af068e1dbc30a86170d5e1ac409a8b150b190d1e0d786c3068e0234516877706be08dc1e48d8d06c50d7e0d7835f0db23b821afca7d1b8a06bc36183470f960f2c85d849d0e4e1b041a8835f0b6216446ee47278e4e06ba53ec1af047229f45568df50796497a53ec6ab093a373453341af93ce023451681af142129ee396912e868f279c3e58ff1220e38340468a2d14220d1c0d7c1af0697286c2f9925a835f005c70f8c390c5606bc85d82bd092e0f2c7704347811a28b42ab86d5143617cc55542159a1e25e20d7c8ab069502360468a11068e00f46bc89e7042a06bc5a189aa842b0d1c561808d94220d1c4f3855f0aca08544bc8b71011a27540d789ab01fa00b471b4a4b994e10ae2158729084632fa44cc039001d1bce30480ae8c6b245c46c8a4a8c67182453e45119d6e1442318cedd138d10fe1bb87cb068a2efc45886c30e0a30ec35d44078c1e180a200c6871f3d0dee7548ec884030ab45f88e711ce9032e5f689e6802f16440658017026e025c51791c30ba200b20dec1c506da48aa00bc017019704dc53d85ab037a099c8ca8dc50402032c3038d0b0c6a1a0461b843e840306f453d91950b5604dc2008d43038e070c128825d0ee2182c01e8a2d229a04d41b440cb826e0dec2038346802f04dc00b408d898a0d1a00bca2f145a279c65a808d0402054437980cb0c0e005c65342058d023012065c205011a08040a886f3060604dc562802d1b32032c5168fa5245a3c8c68242058402054409b808d135618cc1818f45158a00b40658a2d245a34140468137135618cc7a2802d145a48b4181820102a22b1406586f30c620812065c0cb002e46243c4c0c905f51bce5628dc48c6304dc04689ab0c66101c100815109b22e2c3c444078d2e0dea200c1bd04ce190a102c20100f60f1c8a78137011a26ac3198f4502a2163c96284b509aa018c14a8212840304dc04689ab0c660c0c1008205145a00b43038f170e521002102c2010d8604dc04689ab245a0c3c4bc82050ede1dc4305860d231202ac835812b1382099c79d4205826e02344d586330f2e320c36a86c31132455c517877d1d1d080609b808d135618cc2c88201015e070c53d8a2f040a28b464186310c75081609b80972385080609b8607040200b451642018c1a182c30387710ede04dc04689ab06061e5c916830f06f625e416d80ab05f60bf409582010c8606f43184201826e02344d586330606070c100820500c6043420392e08c670d1c4c9830d145902361818137011a41f454181c7038a29ec1a38993145a0c5c69a86330de625e402882d1097e18ec3038a9a95071e3c1728051015d02361818137150628b4046802c9507054409b8797150606fc0e381c500c6264c26184bf062e34d44bc8cdb0c752a0e0a8830315060b743b88b8b015d2a0e3cb813700a202bc303860b0c1a0dec060864312f212fc18a839f13a91bce18186331f2201441cf900b0f1e02ba319c303055a0b7a318c137057e0c3c186922d12f2264c4f38633086a04dc517818b1afd06f625f81371422008c4f38d4d0ee2181c318802d145a155c37989ab037a27dc4888a8324591bce7138f7105b906f609b8d4d0c0e00b45168a1113ce155c21a85910a3235343198a7b0de606f409b89e7015a02dc69c89789a9b18cc6a1ca7b026e279c0118a1111321ccc1a38993135628b41868cc09a7337143b8860b1fb6158405585770a8134d633d837a9a1b1a1c1bd4c618ee631847544cdd9fb602aa602c1291809336e30580c0824f37140a9814f024e127c0554ccfa4ae48f417d4ccd84ba053c0314ca781921dd226ec3230fae0bec6948d0509ba151a646c70b0d7608ac8714c739fe2025c0534c6b88ea11746188ea89897111424344a18d6e)))) (q (q (q (ReplayFast.packedGroup 6 0x2802023c42d193500de0328923008e254c01b8bcf124d0196032893b0106021c0c7894280cb01940238953006e249c12e8337068224ac491802d127e07344a14065806e249c023895303ee3d342a489430106021c12e893b00ca17c212ec037124e011c6bd895283ef00dc49380470656254a0c7c065176905661c98cf481bb3aa422e80dc823f1dbc75481950c7903d676d8d37155e1f82059c29b0165034634c81c505ba1dc45b382b281670cec63a406980e6018a023c943008e466c49b40658b6e16ec1a9404792860d1c023893300ca256c09b830912560c54491806912760e6c5f883e30a0e0bd454a842d031d01a603283531286020c043894880cb250c041808700ca22a449d40678f7e1fc2032c04712660c544918303006e249c025c88101e9011e4a1804712560c3c491804b12ae01942da8ccb12b616ec2dc893b1cb624fa025c04712560c3c491877d12860c0c025895b0f6e019c2dd893b126e3da42ce8be1125d019e4a1804712560c3c4918065823e00dc493869f006e249c2a8818b1275012e01b892705361fa440a8c1906a60db42ca8cba8093078c8108074808f00dc4938303008e01244ab8943068e07da024c29b22be0e8c40d8b6908320f448554047806e00ec493403782b2254c01b893b008e15444a14047806e24ec059825c806f05644a983fb062e248c186892b09ba0c0c0328067009201a4023804b006e234433a81ef17e208040ca80d10cb2255a206c2b5206109760ac895304ba24cc189806500ce01240348047009600dc4688675080f008c8d0425d92b609744ab880d02b2254c1fd830309ba0c3418b892b12462e1c1d187dd0fc10fee49b894302b2254c2ab802300ca019c0248069008e012c01b880711a109760ac89530eee0194033804900d2011c025803711a219d430141d1855a2ff20e6c0231cbe24da0acc6f302b22c1c499418f98ee250a0acc15906060c44175892282b3101c495803703de0fec900836d06e20ee449782af18223fa40ca81ed00fa09ec5ff4101826e10b2040c32102022e5201bc1d112560734499803712a600f42038956806f074449581cd1266056401b8727010100de0e8892b039a24cc0ac8037010310344ab403783a207bc0c781990392097401b867b0ee239f431c892b0efa00343b98a7f000230dc497403783a224ac0c7804900d2012c033804700ca020446a81ef006d07360e8892b031e0124034804b00ce011c032808111aa07bc28a89530c7e00de466803712ae1c9c0cc81cc8c7f074428a8953031e1dc40f7867b0c7e066473e8441019118fe0e8892b0e4e1ec44ab451583a224ac01e89571286207473089231a7e24ec28a893683a30ab40c74159831e07440c784dd12a60c14499815910321b744ab4159831e13744a9830302b1137618681d1855a24aa0c7c18f03a2254c024804b00ca019c0348047119a19dc3bc860283a300f44a1895709ba34fc0e844dd807a255c40e80fd1266101c495440d87020fea0c7c63f031e1374303867f0cd238b46b981950e1a256c206893b12a6250c2dd9216881b020c04380e715fa3aa46d0893f128624dc2da840c89bb19fc303803d1cf6250c4ab84dd18d624ea31fc45d127619fc0c7860703de196c4a9803d0ba2250c4ab84dd0cce18fc0ca863908d244240e444dd8dee1c3426e40b38166250a32dc60708ba24ec224867f126e196c4ab88450d4624aa422c6e70a9a00347fe8eb314fe24fc5d8895a8cb7181c0c7806f08ae196c49581c7037e018c061884506060c4c16f83a112651ec649b865b861a21120c7c65b12a6063c495830d0f62255c49b8845823a250a3d8c18f1256196c4a98727861a0124034804b00ce011c03287eb119a06cc33b8eb48cb7196c379c03d12ad196e0c7892b080e24cc644865a83a3074449d46dd8616248c41a865b9276250c0e8c1d1126d1376553895a83a3152c0e8440787020c141fd418f831e03f44a9418f8092012c032806700d2011c0c788cd080e255c3bb91191859063e203895722322a74460818e880f034488c83ae85631de461640d186060c4c16e83a31265032e02087cc810303444ab80cb0102101c15884dd12a619663bb860392860d1c8a544dd8666221c3d885491286256c90e85bb0abe24ea158c4dd0562254a26ec4070196034404089570c1e19dc4a386d5055a01bc2658a5b066224ec5608922880f24cc15889530626132c49d8911126d0ac607e808083ef24dc0e8c59d18ed02164228c9c81030744495806900ce0194025804700923a9c46680cb0102074c69540818366021404081f7060a0c34185893312a63d0c491422b8cee47ea0e8c60f03de241411581d104be180a139c6d5080d08ae0f78905019620e431c840681a3032c1158947115e034440d893281a308ac4a3860f01961b7431d8bd5007a254c18982730e660ac4068835f07322e3c25f89370b5e24440a8893b18c240a21afcbd508da034606891ca84e707bc065822b128e183c36e8bd5120a180a115c0cb03de00f44a987790cee085440d89330626468210ac60f0e0a1b5c35d86b90e8a1d0c572827309620a740d7caaf19e9032e115835f042a0c0c33f860f03de0c4c18b830d1266248c49583a322be401415682dd11c6317c26780cb035e19647ff435f8cfe08ac4a18dbf068f155c49b4215842a) (ReplayFast.packedGroup 6 0xd940eb8127076d20ae4528aeb11a5120e0118482904f371409a858c904b1b34365856a903328344f990ff0b6e04dc50046358c7e15aa01bc0370c6900be017803717e50f1601780370789000e01780370005204e017803714c9202e01b8958889b00dc2264379806e00bc1bc438b806e0e2a3e4c02f006e20c23d8c037005e3f1a3c3c02f006e3cf2393c03718351bce0178eae8dc700bc74e46dd806e3a92351c037005e2502035c02f00d504f6017803702791a2601788248cb700bc01b8a488cb300bc01b88468c7f00dc01788428c7300dc415404f806e013a301c037107517c601b88268ad700dc41b4551806e2e4a29fcdf51aa514be4e4853f1389122e01b802f0f6e3b7c2e2888d175a22fc2e4882d10fe3a0c2fb85c50b321edc324844b089e122c2b6452d85fa31e417c44dd9f2e48620e6c1cd18791066159841889b7419c031447d8f2e3bd220cc0c105bd0f564ec85b713b50d1e70187d085171b0c6c7403385662c92018c94f02520be2017c031122e008c47d8033123e0a2c473855b005e309c47b404b88ba1a3419190c714a630c41ea402f91f600c448b828b11ce012c475802f121e343c02488ee8517012c47588fb005e243c01a8346809723ec0188917009619bc33b890b051613721fdcefb0cd10d1e0188917001a0d1c47f433398be0bd66b9908283fb181c0fe428b805e243c3038031122e0c5c186831311ce23bc47b81fd855a01bc23c8330809723ec01889171c0a00cc48f8031122e00bc487804b062e0c3418988e711de23dc0fe839b12060ee45b58906809723ec0118031122e1e7c2ab890680670a2c477804b11d600cc47f88fb0062245c017890f05ea241c2ab8333004e242a199c45d0c0e3a6c33f87210cd23fd468c42f58062245c199831307a623da145c04b006623fc017890f057e1952025c02f121e00cc46188fe806b1a34522403391f600c448b800d07f500c601888f7005e243c3448907006604dc4438813120623bc47d85bd151a239a019c03311fe241c48f85bb0f2600d477f88fa806300bc4878907006203f4477403191f600bc487803119f6374c4734033805e243c2af868911e20412017c2f511fe00bc01987870066242c02588eb0ce610641818321051623ba20cc03305ea23fc017856a80971064019c023122e00bc17a88ff0066247c02583419732064e3178b228097064c473891705ea23fc47b834106060c4c02588ea8683245c483919b11f5064e48b8033123e064c5e48906832703ac1878315062e23bc47b8a8111d500ce23e82f511fe0d0406f81930ee63aa428388eb0cea201c26d830305fa064417a88ff1d5200cc60484df09ce244c556905c8a0f0ca4440419386820bd447f85611486115422c80c909b623ac19490131a0a064a26dc47d06820bd447f880706060c4c73a8d0511ed11f6483855711f50d06473847d11d60c5c1a0880688fb239c23e88ef0682227223ec341181a1e74485831501a223da1a0c55d120d0cce18b847c805f241c017850681a30cbc0688693038a0d02017c02f09b623bc19989170cde19d433888eb1216071419780d106830e7c07cc6e91b8100be1998917005e23ac33a82f511fe136c477852d12360d04485852f080d00be48382f511fe136c4778341121614b448d855111ce4a9c05683330a5e245c01780310aba03e22a8d2a7063a22047548a6f018114be47b891706060c5418988e711d6220495380c10c162bda1a0c333122e00340198035068114b61998917001a00cc01a83410f9623dc26d88ef0666245c17a88ff121614b4181831511ce0b8440f452d91f60ccc48b84dda336241a26dc333122e0bd447f84db11ee1374187830d11ce23ac48385070a2b19bc0c545078666245c92d88fa89bb136c47b881b120e246c1998917023a23ea26dc90711f60ccc570891686672044199890b123e1e44019803516de0bd447f866f0ce623ac1958c80892b245411c929686670ccc4778495123e04dc40588131206246c4838cb311ed12561998419007a246c47787830f221fa417a88ff006600d4347800108ee194c48986d510721b8c48286090d761afc3848425119e141457543338666241a23ec39b11cd0cce47d8695083223ac17a88ff005e00c45ac88e70ab211f41998a7711ed11f617a8df311fd106617a88b911fd0fee291834686a70714004864285eb0bd448184ff0f2a00c401a852f0b6e241a17ac795006200d409b891f05ea245c48385510a590d1e2a68f10868319c45b742f58c8a00b2166c67f0c0e11745ad866908fa2eac0ca84db1d5229ca13bc685175e09dc58740a186421dcc3b780a111d23e6a12ece1113b108566e2812b015507de15681e321320c747ae8ca917ba0b7a0e6ce030f92280a0d3c43d133d049611c8231025e049424a8062810f01ec5ff40838dae00f440d8abb134e1f84557881b0dae00f427981a7142e020c50f8087131e1a7c76d40838e0a020a0d3c6091fa9021e01e8aaf09e6069c0438a2c834f0e94557839310361b5c38391f1154a41b2043c1b3010e00f41c981cd13e62abc279803d072626f4150836d13c6008c36b8a31059a25d40568561034e328a0e6c03d137a1f0c32282a113c6008c29192ae831f1a7c7cf40839036020a043c81b007a2f0c2fb85f9143e2894041c6850dae3e7c10a4065807a)) (q (ReplayFast.packedGroup 6 0xa8416989be80ab160c6398a2f141e16844fa82cf135221dc02a45a18b420b3e0168583085a279412e84f9059d16862af869b172a26a2167c69b059e16822f4c12f06c917462e488bf0cb5154e7cb8c22811300b46c18088899b133431f92348857138c17e817700d90a3e3038a6d16c228fc147842b019111d64e985830bd228ba166c42d10ca028208bc5530abe45f434a8c81141e045c1908977135227941668435033610b45d4419b8d2a14140cd860708e90b362c185530abe45f434a8117173632048298a0f059a3a5401684eb085a20a42f745538b06154c76e89d3022e25dc4fa8a2f13ca283c2e889a918b610b42f4c097259611da2a9cedd022e25dc4fa8a0f1736154c0168ade8b4f4a9c7cd45838d3604dc67c89d30b060b3c4bb8b9d141e10b463f89e48b07160c34d813719020cb419089a9085a16822c1c1371de6011a1e0c50f078115660ca81ec8a230f74533443f90222c3a212c07907c2075a1c3c60b084a18ea07dc6e9252100a601480fb0f960e1c3f48e4f005a025c07e8477034e0ddc76e88b0870f03ec40e85b5011a04dc2c187b308ee0e1c3ea8bdf034d0e1e046813700521ecc0118386805316d407d80291c9e023401680970c1e11dc40e80fd0d061c1469581a715ca1ea4139843e87ab051464e40fb87aa03ec4088e4e81f7025c23b83d50b6a14442ac802d0d0603f459f87050c1e34ac0d38ee503d2003c6e280fb1fc514462978137011a025c23b83bb23ca144407e85a68a2314bc09b808d012e11dc1dd83d50d3a00b41478d8303c602242888fad149619a2288c559026e0234288910f0c0e0222288c137127a02321eac5b50bea15645768e4f1a8e17d42ac83d50a5e16d4576808d07763ee40d387831f3a144400083050f262dfc4f585e9219917d61ea8fb91f3a1ee42da80230b4e393c3d989092489169e0118137012e023423b80010f2639cc4f58cf7133514464c385111305156650589f10a2316ec2db808d026e011a1eac51107aa1f2c2da8137008e1eec2db85950d1e2bb44c680ca87ab15641ea4583900a20041f08713109d15662ac80971c9d15662da890887ab0f54288ce4f0d064b121eac477004614bc4f58137008e10141ea43d787ae1baa077c0ef1ca2270224ac3230252078c5a5445b9dda28221bec69f09e6121a1abc32923120bf213bc8490cb1095e22d84f10909087e10e8257043d07ce72382070bbe05ac08a40818d0a1c3413b8b5680cb185c24a4047808e00f4501837d133a01944e3808110462d545284081810226141be899d00ca271c02389fb007a280c12e88110e0e200c0f983dd08ed019612e83e906ae0df44ce8081130a011c4fd803d1406019460a437d8d36169c12e40658102261402389fb0ce627f403280fd13390196023808104ba26144fd88110ce627f4859896b1d8609f43cb8065085a276453189f884bb09744fc433d828a1512042c32716520f1c04290a484bb02844ec41078efe38c2050c0a120aa02840838a0304ba25ac2ac8b8d085a011c4fd8785138e0cf458c899d08ee020402389fb0f0a2f8c436425d865a1a6c59841078f2e0192050c9e9011a0204023825d13fa00f4501842d171a2c745538b370d36079c4ff86f70772041c4e38a67193626745ca92bd0aca028212ecdd30f2e019413e842d01fa0972040c79700ca10b44ec8081179e25aa040c081133a222c1be43879046032a1bec081133a2d0c2af8e4f13f2131463f89c6810302042ac89f8867b02dc02389fb138e0c1c1c087850a361dac90d40818d420204501837d067a3e021bec9c7008e27ec0f788c50f9227e2040c0b7008e27ec3c28c510a3627a43b18d7b067a32641c089c6808f011c040881d138d0206040808d1022011a040c68f01020df41968b3086fb0fa43f4803d1fe2020434789f916420ee4083832d056a2cc44ec82fb0ec227a219bc9051c5d020601e87e90d1e27e419b8a03004627642168f7b1632267423b80fd055e27f404081bf064213046408f9b1f32393c0528aeb175a27fa040c68f01020cde19b899d007a280c4ec8f7b13f10cde5e7896b0d2e00f43f48337156e32042a489f9085a2b22023c047007a280a02bc0a515d5011e3478fb9133a27e4023808d0c62271c7bd89d8808f18c44e3803d1406144402b804712d617d41be899c80af11dc2c183871001011e31889c7007a280c347805710462174023899c8a2317f4303867d1d6e14444a68fb9110a26744b58b5f13d2081c6a88e7d086a18044ec48e7885a1f422fec5fd08ee06061ee880309ce4bdc8078175030117f631889c7007a1a3c2fa8a03110a26744b5837d85422c9c4ec40578c120df436a894d0c0a3394576805702ba1ffc0ba8171163617f434a8f0886fb182433e837d1a11015e40180570d710df6288837c8c630fa431841c183820af246ac07d00f2177a25ac4b51fba200a468c15107560b7a2b6ca2b1c9615b2466caaf21f914b615b852c91870dac13d81d6918303240728f9a91530324180487d80fa1c4c43e488787ba3b8c538487f8c1e1c64360484f8bbe003c8df880485e3032417880aa908f11ec89d450187c61402422c9770aba3442421cb2f1ae63b94007483b8c2e1afa41bc60b0c1a0302416c2b5105a003a07cc1c5063a03e47c948318c161dd2416c3db03ad049e09980791dfa) (ReplayFast.packedGroup 6 0x3ebc03443c98792373234bc29b065e104232cc0c72149160e06889848a9b011c500840f80ea2cd21a3c047140201d43bb816793b21e740238a010aae27e20a4c31b055a3414207814902ce33ca13ecc0d13f901d60238a0113f201d44c2827d13f619dc2a6427d808e280403a89850626271c4fc827d0b060db41c689d90eee16741a3458384fa011c5008075130a0ab418989c7062e25ac4fc83030eee1f2c32c82df05ba09e40568837037e211c4ec84190886335c1dac20101be33ac1cd90af1d5238a42a3407584fa01d44fd81c5008e28044fc89d90aae1f2c2168303055a160c4e3831512d60bac1da8f828b070714915836d008e28043bb884b068d01d613e83030f96011c500861b0d2a19bc33889fd055a160c23890991eba078c7838173091e40845ee8075001e0b7c803889b07651a560238a0113f2153692d89d88a2b05945a6427d933a011c500830f12d60c344c28309138e276413e8047140227e428a925a84fb27640238a01061a261418489c713f209f44fe802b19ee26ca13ec27d13d227640238a010eee1f2c216854d13fe198c2ff86948a9b011c4fc8a0113d215343bb8f39181a452c21a89fb0cde20e234ac00d0eda0b0449a468f8d3207141758c648cfb28e459a466994721e7a32cc0471402155c4ec463187aa0d8a2fec9f9008e280451c855d059625aa2fac9d9233627e22f7c9f9008e280418485d1a3362762228c80d008e280431785a1164627e44f485d1100605742f78451133917be4fc804714023c942f2c0230bab2f4c4b545d1808e280440689f90c5e168459189e90a021ffc26c85d1133a0ab401189d920922f4c4b5831f0fba17543a145d18b42011c500880d13f218bc591845113d116865508a950a010fe61ee82b50e260574103817107f1160e0238a010cee19c44c28d8313f91596511813713f9157e19d80bf021914f622e8ea90a8d13166b98e48891f0bdc654448b8cfe181c22e8ea901ce039422088ed086505a614d8411148e3e7c0b48d7288eb0ab454444298ea62e62209c50107bf1cc454a435187c20f7c00787130dae2a5426f86bd06a21f821fcc7f91a360c021f6ccff0e1a2c3c46384e30a010f961818c650673478c4654327930a04dc4c942eb906e1e3a173c2cb12e10b4e2ae8b34859f1da432542cb97ca141c754428f8ef6156c56a425d881e1cec20941f58f2217242e3863e83cf23a467941818c2618440608e1482f312b428b4085864e0f1c04282fb05f20e4464e894b0a8a07b208bcd410dca2c8c173410599fa2c8a044c8db0a8d00a60148089022e16743c08137008e1eec3e686c307c900a60148811011100a679a8321060602240148105022e16743c087cb014211dc58c85e4805315940144105864e1a6c7c24029a2fa02240508179011220445a98029026e011c08b87cb1bde372439590ef020a17920bcc089026e045c2af8ad1102202845a9859d0f0211ba082c59d0b9639bc2f640a1902206044844089822e167404680890f222c1c0508105219e2732082c1790d06041405081170b3a02340448b070f260fe4691899a82f3028408b859d011a02243e58c730f021a747ce81791b060a3c06541798f221d746b489a3167a05e2050c117011a02243c880fd005a27f42dc859d160e27346b483210d362cc463f897081131e0404484c5014200040fa40a1822e023404481e70d0600b402385b922fa1524262881d064e1f2c639859d0bda05ec3a780a10ab22c2c7f440a183ce1a0c016804706c23042044c7cb18e6023408b80890142011c12e8321059616e42ce87f10bda0fb47b142cd9702174212ec1170b3a023404480a1008e16e43e58c730fe20ee469181170b3a02343c080a1008e16e458c8477056a31fc4b08b3b1cea0bec3b0899a8143045c2ce8781012e2afa044c117011a1e0412e80a1005a025c07e84770002235c044425d8ad213e412e8345022e1f2c639859d0f021f44237836d055a0b3212ec11709f21f2c639859d0f0211dc15a87d106da09744cb82cd86420b7c056851b05971524690425d822e167427c8cb9091d07d623b8097008e20741b08084833716e474341178d36045c2af90551902414c0fa819b005a293422e842883eb045c34d905519020c844cf825d1391045e08b8a1110220b2c016804713d61a6c85987ad12da0c845e3899e822f0b2c01687b3022e3d0c17589c90672348c4cf41178fd20b2c5048117149e27ac3ca802d0f66011c60080290d363bc43c090ef059a272458c879908ee267c157848b1262491c50383b90c121b540fa8ad71fd1045e4f582cb14121e5408b42cd95964b6a165c9eb0d360b3402382cb0a9243c43918f43133e27245ed8f5101190b2e16789c9059a03f4165899e859f0b34023869b1e862b2c5458928859b00a44f58137012e023423b8793160e32c2165cef10f3109762e58046822f00a4743405580aa045c4bb856505960b34478825c859b283c02a85830b6a20a46a791108597015427a853d239d097608b8583145e283c02a80fd1352191463989e500460b344fa8793000e26fc04b82cb04b90b3608b8977106a0152165c7930a96223445f85cd09a2000a08bc1170b06283c02a80fd1352279423a82cc822f160c02a80fd13522794011811714323d0c40e89771d8602dc50784c51322464418583270596))) (q (q (ReplayFast.packedGroup 6 0x28601e80550052028482a89c2814300f402a80a1011a00a404b842d06560b3410882b5064203f41a38563075214cc45192bc868f0c8469042cd859a02861ee843f01410b3601e809705990cae6918998859b0154014808d13c2011c21689db059a348c4cc80fd0dbe277a166c0290f76008c4e18edd0195084601e832b056a084416680fd187d0b3602a802916ca276c04b842d0422277445e89c3008e1eec01180a113be023442c81070fa22b741c285f10f220b32108c05500522d944e18097008e1eec01182b511ce00a41b6838106ba2662077c9e1175a277a047c477137901d60468a2c808f084404789c713f2011c50089d900ea2614189919a80eb01d41a88047140227e44ec855706ae4a9c2a6407586a2011c50089f913b20d1c501807501de0abc1cc82df0606466a1a8c047140227e44ec8557068e280c03a87630ea202b41a880ef097a1b5c6178b8e87530ab42c24351868e0d4450142f18be23f0a017c5eb0a4e1324017407580ea0846108899c85d7185c5fa412f856a30dc54486130c22234c07290a10601042e06f82b51d16151c23190c11cea0c046a8810b05e204bc6fb4075808e28044fc808f138e01d42f241638aba0c541d74075811e271c0238a0100ea261418985f480eb011c500808f0bfa103c0b181c513f601d44d98399008e28043bc808f0bfa0ea20b1c31f00ea26cc15782dd004601d44d9836d0732239c5014075808e280404789c70bde267403a8a0302c60c0c1898315130a25ac2038451055a008c8e0808f0bfa011c500914b0cde122c1758f828917023c2fe8047140227ec6068c8b08e227f2228c08f138e011c50085ef133a09e402f85fd038a27ec60689fd15ea11c2203c08f0bfa271c0238a010bde26741568f59004627ec1d4d14b181a19bc0fb89fc84f30ab4713827909710b4618f82ad1c4e09e438f427d83d224747548b0d018102961dd800d1d82378203ac08f138e02941dd8047140227e4006807506e23b3c3f840a58b0608444ce827d13f6122c71380a500460ea437882d1008e28044fc808f138e1754088c60d0c0e20dc8c4831f0b4d02960238a01011e271c052845112d502965028211133a09f44fd848b0752389c37882d106ae0c7c66881110a1e029406085a68753389c37880471402023c4e3860b0886190431d81c50cde2614189840685a31dc415982d10751122e1568047140227e404789c7091625ac7ac898506261742269c39b0a02037c2ec81908917011c500808f138e114618a816286a3023c22889c684fb011c50089f913b2155c502835704f9084604785ef138d059e383880d06a2200a047c583011e27f40b3821113d214c42ee81771232059c29885dd02e2023c4fe821113d2134c0238a01091626743be800d000223f44d945dd811e27f40b3821113d2134c2f184651bfd14c604789fd02ce08444f484d3008e2804245899d13f6206c2ee85e30a620a6c3438dda8bbb206c0b3817702d6177414d8323082d17760238a0109162674298d1011309134e7808b228423059c04789fd0a460d5c2ee4167811e27f40238a01091626741088a050a6227a40b3830d130a023c4fe802b1ca227e459b83b90252134a298c167011e27f4245899d008e2804181830d061e26144b581e301be220483c8ea9215e151a0b3c0471402122c4ce877d02cd08464078f0116ba14c2047c211078e0d1c501881b068e280c0238a0113f227642ab8211091626743be879d0606023a108c21113f6011c5008671091626743be89f913b2155c8a542118422011c50089f913b2496c1a38a03101e011c500866f0cea2614373829b14fe11b65bd8aae84230d1c501848b133a26cc322804714021df400680010d3211b440d86e7053608440c78cdf16f60a14557806316261f9a2fdc80f15a5122e2458583868e280a245c48b0e4627fa2a6c27d13f5122e2a6848b0b060e8c3378047140207dc4c286770bf627ea245c0471402122c51c840e8a9b122c0238a01147213121a0c81506811316011914a8917011c500800d0a9a074c2458449098a27f42c18650898b0c6c232846303d207ac844803919e5122e34a85830cde15340238a011862078c0f58ea9130a19dc4fd84c5091634c4580454d855a153439590cb0cde34142c184650c59160e0238a0113fa19c433a858313f515365f8854d12d51c8e1d18cf48a9b27e40238a010aba15348a587a11b5e280c3bc8317133a1c8c31b472b86363a2234ecea904723ba2336c855150a08dc5914425947230321f9c14500290dce0b8842486af011c50083f3020a28e4207816307e604140238a0106061cac4c281e306e6271c2f783150d3a26744b585010ffe0ab4271866d18660d5a1b9c3d3101e0dcc0ba84288e57011c5008313061a0c5c4e3899d12d60f4c4078429055a317a1f9c04714020fcc0f1898502c601d41898a031996271a1f9c04714021c3467f83f31f12280c4fd912d00ea011c500886b0f3a17f44c2466d8c222ee4230866c82c727e402385d11401033e156860f019e3aa40f482391bc62ffa0b0c16102c63162391c9fb038a2612374c86921b51b961cc81f6881f103c50146a1863e2cb40638f648d3b011c50083130612261484c899c8d370ad45ff83d587aa0daa248c325056a333a092c28502ee139c0074069846e08c4092800f0922) (ReplayFast.packedGroup 6 0x4dc0538013025a15dc1964013826e004c19587b700ea142c24f858d002e286c2f9872d00cb2aac4f34013805204dc05382bd024a0194161836506d214341188dc50b6202c40078b17146a02bc00940b19b8a05dc0b9858f0f3602aa057c137014e0af4032850d1b8a16c41ad87b700ea005c4f38a1b0aae17cc89740658052049409b80a703821edc05780b11f220e5c24b8065104e014425d8a87103e183c6ae40b1826e029c09283b7026e029c0e087b7015e0af4114864b01621514007817702ea049a114c1c10f6e08a41ae40af826e02ba114c13703821edc03a8229015e48b2114c13703821edc03a8125014e15a41c68f91072e275424b806506260c54413832712f212ec5439189045107060148125026e029c15e8a2b0382274c1ab8315061225dc4d483b70782371450a4357805228ac4f28357147907060928137014e410424b8aad06ae07021e0c029026e029c09283b70a8a28ac8c4803901ca25dc00789f50162155400943b7955a2b6c4a54125826e029c15e8125093a1acc35a86ab06d645741ed800e86bb04dc03a80171356286c2f98afe824b04dc05381250b1e162c6e28239107601442864125805204dc05382bd0dee1d642da84e715f237144138591024a0dac1b282371a52345c51c820701560d743db80af13ce37b44ea8a3d01820c544bc432b893e142c2c6832b06af00a45158a0f0aae279210ac1331be9004e1958137014e004c09a857d1559004e0148137014e0cac15e875114560d5c0a981510a1a283c10a801313a646241cacbd312ed0d5e09b80a706ae08e430b8c6286af00a409b80a706560af42c88763145600346e28357093a2c5c2c789f50b6a0d745d180aa86af04dc0538545001d0cae09b80a70c2a127c1ab8029072a27d4285849f0c2a04dc05387631456003429285b5065605dc15a83650a6e2b34219432b8a4a006419585de872b04dc05383950a4a15146944395893e185409b80a706af04b4099853e865b2de431541c1826e029c0e080131b8a02c42c683c9092e127c15e8ee08027279409b80a700260f1c0148137014e28ac52b89a91a1e46244bb4013826e029c30a849f0a4a0cac0ba83c9072a004a0e0c357038202b42c887630ea2146c4f241c19b8a04dc053832d026e029c15a81c0872b08dc90984c30b01070609b80a706560f2429281c106d608dc69441c180520d5c6e289f5026e029c3b18a2b001a02ac292832b07920d9429b81c0865704dc195435d8052279451589f5015a24d21abc0291b8a04dc05387511456163424b849f057a16c48208f9113a63dd44d4432d857a02aa0e0cdc50b6a15d42938449121a0704055432b80523fc40538a2f225628ac03e8e1f02760cac8118a39225d0cae0148a2f22563fc46868a2b014e01f409d8dc5093a163c51c84e31c3e28640148a2b17660bde6068a20845300a47f88dc5014e0ad468686151d4202ac40f815116f21d0a09dcdc51a522c5c09d86150269057e11b83d9189104560148a2b004625dc4e98315194a27d2081c715001d027e1ca822910ad00c6014866f13a219d44bf90870772158404f8031135a0f744e489c513aa24c459b80471c3e2252018c02906521a3c4cb866f210e27244e189d1068a0f9c0188055023a274a04dc561138a2724337807b01360ee428083db13aa310c4d6409b93860ca43478997011b02342208788811b23cc4e482fb056a18ec4d686e719ee274a02bc043007a0b2c84380570136076c0468e59022a23cc03d81891f4e03f62798896811b036c046409b8086087417f8f570372023604f8d752311015e8438043252a027c72c84f109ae0bdc2428423043a06e48c4403d83c604a43038c9280630c241818e55006247f433889cb026e19bc4e4805513a61a2c01e4055826e1b9c4068a7914fe3f540a987710c1a16bc16d8d151ab100c633781e3006100f609b80470cde0c2472a83030ce2272c1658043210e00f41b6922307ba29c415a8821259a05c417d85df044613640819188807b1eec3be87d0805b00a40e6896322d600b43ce803d2546265a01ec309113a2592016c029141a27444ba89a71b6228aa014cb07005200f41964029807a0154014805701fa057c04d808d005a00f402a802901fa015c23b89c31ce60eec41a8a6082bf023401e80550052057c3c988b913ad057e046803d00aa00a402b84770f7a03f4195899913860eec0af8ed71bc22cdc2da883e86a304dc02343478b2631fa196c02300ae11dc09b832c81fb03f4016c02d00ae11dc011803d065b0154216802925c906063b88180865700f402a802913b50c8630a8fee859b065c7bc4211a56e33844cf4085808202120eac9c30b262722087c1d7193a01740a290d28143054c1db4097833a0f546c940859b1e1f3c4cf83811391015e04b803d00aa00a404280570656266202bc10f03aa025c16680a10782084415a832109820ea47cc805711d10cae02a8047085a3d2a087c03d00aa02141f48097059a00a410880470f76183c07e87050a6a1a0c4cc8ee50cca0a7468f8fb1021e1ae20eac32d1b520cb401e8055010a025c16680a1078200a410880470f760ad47cd80db231218543ba8431084e37d429a81d50d72072c36186d914a23df44cc4085812e0b3401e80550052084415a89c306562074042432b807a01540148eb91385)) (q (ReplayFast.packedGroup 6 0x137c84940a98c121c1c36a86b9015204dc348863d094220e20a0c6911071043e0148137008e27cc27f8819002615b2074c0130fa102a636a8632812f361c3e84085805228ac0068137008e16d45918a3919a627d200bc0e907ba0ad409b801700f2021418081e504f607ac1b1836b09da051409c40858052005c03e80e9073a0f7415a813700261a6c13d8233181e021429d80df012e10b405480cb005203a41ce82b512ee283c5e989d31482440a054c02906060e7418e90a6812f00a40748137073a011c5158f211b1e2832042c017026e01f41ee869b04fe0c9a00bc2b507ba05b41b2836d01d2050415a813707ba005c0428097181e0c0c0a181a50eea02a4074810f032a003a087d033021d05b615a813707ba005c0428097028606943ba819702da458c3898a851646143a054c3dd16e60ca47228a85056a04dc04b8143034a065c054819581ce143a0a0c029028102a63899162810b075c0e08630802f02a415a83dd01d20bec18e8ea10602076c0428209041e005c3fc8b2307f206542ef40859e0e36d4447401780523a8415a83dd05f60c7418081e301d20e7409b804700262a140428a19002e2882054c2b507ba0c0409b80a903420674101836b02e22a14394890883430ad41ee8301026e011c3f4801303ae07b408c870d150a16d45918af3085a15ba054c2b507ba0c040548775034207b432b86110cbe234c542901d09b208564968c6d0e8d02a601482b507ba0bec181830101d202a40f68d9306da0504087c029073a429a054c2b507ba04dc6a881d70152085411e8363028a043a10ac3dd1aa20ad409b805d021f04e41b9870d150903a607482b507ba0c040878d9310aa09ec6da823d00c2017412782b507ba0c04161820f112e1dbc305882b001e1c4c542819589b21d1a087c2b507ba03a4180810f033a09ec1ac81d6821f0ad41ee836b028a03a4180810f171608a4162827505862c8c0ca8f6f0c86047c10a4275821e03a4114814517160ad41ee82fb0602079414182751d520cac34887470c8638fc234854286570b5419b42c5856a0f7418082c505860a0c193c8d515090b1615a83dd06d60c0409b860d032a080c0b88f6f0c790b0e0f6870d11f219ec54284e30ff24072114c02906da0ad41ee82fb00260c748b58137211908562a0846b0a8d03a61ee82b5026e03a41ea836281d303a41ee82b5026e070413f8a8511aa039429c860b186d07060eb823d00ba3272074c3dd056a04dc0a1823301d1050e870820281d3043c0748a850382039c0a141cd80521d6c59a41c18052043c0748a850e1a04948a282b5026e0f7404b8c0f0606033459a8029026e011c4f9881919a504960148a3481d300a415a813707ba025c6078303002605d459180e9064a0c7c33e8e4b0e81043e01483dd056a04dc0238a2b001a04940e68a85021e080c119819d1646338c180410f87ba0ad4087830111860ad41ee810f060207345428125144e04dc0e0827b06c6051409c80a9005228ac15a8c2b13220f7418081eb144219d40e9800d11aa08542248650842b00a415a83dd05f60c0c5738a2a83830ad41ee810f039a2a14092800f09c6136410a8363028a23e45c581c0842b07345428125001e136415a83dd021e04dc11e8db500ba070409c80a92051043e1ee82b5026e043c1ee813700fa1a6c13d8c0f06060d5a0e6c12507ba0ad40e6821504523d1c0eb4229826e327402e81451abe215210ac3dd056a2f9c18041cd824a0f7415a8137039a080e1b183f306d50736092827f02871c4c007412587ba04dc03d8079024a05d40b6869b150a324441682cd034a1ca4397863c824b0f7415a8301024a2a143fc81711a35049601482b507ba0c040e98a2b001a289c37b812511a6076c6a88991144219d46a441258e1a0492093c02922e228aa092c07b056a00641b98c9107ba0bec180807903da1ca440a8f6f0652080c08a8643084641d2009c0130cc604dc8ab40a7857a17a200bc0290dee1ba4515401380263fc43838013039a029c00b86150d7608dc092401780263fc40e68017057a3d4c092c0290286004c7f880470f7628ac5918a39024a2864053875122963034093902314420c0c23840178052004c02387bb024a2864053801714560734034860f144219c48b940698d7601a435c41c185f60c040f6820f04121d1a0a1c013039a2a147f841278052011c3dd8a2b0ea245943ce4125802607347f88a850026073405386090d761ae426f88cf024a0abc320863b0d262412092c0131fe2073405386090d7608dc59186b909be177c1f088cf008e1eec092801700d20d9409389a9072e1a4458841278052011c3dd89f514560734893835a824b004c0e68ff1014e182435d80170d7201a411b83cd056a2a147bf840b189e319a053c6d500521b645bc8013008e1eec50c8017145607347f882b507ba2a144018735014e2884092815f189e1092092c029056a28ac8818f9114e221543368143046e0b7c0f6831f110d029e01480131fe2073454282b5008e1eec515860f1dca06d475b9103058a3e446de4017802607342888ff0802704dc0538013002e0af409a82390c2e04943608adb174d049609b80a7042a004a057c61519e21e8a00bc137014e004c09980171bea33c200bc50b093e185409b80a7002604cc0968063002e161c6fa8a86802f) (ReplayFast.packedGroup 6 0x38e0148a0d005a01d42dc80470b6a01cc51589e30b3a2364009802319362c643e889a7011e0e0c15782cf0ed210845358a17020e1ec4132813b001e033e51b813311ba02c2061c029005a132c8c140bb8052278c2ce802301761f44014802d23060fa41b68d8706e2033c04740bb8052278c2ce802d00ea0fa40118b19011e1fc492383b91d520ad421b80a90176129478f836d1b0e188c1cd8cef008e04046ad40bb8052045c46c856b07061f42039c029141a28ac4f1802d0026008c8bf8a35103201ca054c33f117e18fa048c8bf089901ce2ce802d00ea1fc464787d0805b00a409b87070152059c1ce8143005a01cc061842d146a024407189f313c644a405d40e3805228d409b842d073a004c0238f8b005228d45a380e310a216dc72040e38bda1e741f887d0817700a451a8137085a011c5068a1f13e620644f1869f005217ac63f84eb12ea010c2408449041902460148a35026e10b41ce8013008e038c46c8a0d1456285c40c810f13c6040408b8c9b15ba180c78e8841011e0bac048802913c62064506848318fe02ea071c029146a038a0d0cc0d1411043e30a86b90912043a0c3c9a90b2a267a0afc79d181a0c244d04117830617b2080c6cf1b1d026627f80990add038e812912e818704040548167028601cc061811701c505165048a210b2a2f5a08bc02907d20e7409b842d022e46bc01483e902460e743ce8c0d062a0b9a091c02905961d6a08bca0f143228840a089e48203030c3838a8502be2c8a071c02902ce050c51580e301520e7409b8e4b002600a41f4809681c700a409b81671456392c0548143073a48e438381ff00521c1c0b3801301520e740a1802d145604dc7258117055e038c1758809183e3aa450b87d10f9a2b741c286cf005223642638a0d05e2116435685ea81c72f8c0f240c3805a059c0098707026e011c06180e3101216d408082370d761af43b884891ea604642168570820300a407180730286059c05481370202048c1cd814512da2834507831511bd051601480e3026e02a40b3814300e60404091839b073a1424014839d204a2f4c8f18c4712ed048e01483e90246269c4d490250341048e01483e9073a11bc0148a2b137e28645c889908203059c08040e387c6030e3838b231012030c22c850081871c1c5918a8501c62c8c383880900e6059c0a180a90a02048c0618546824700b40a183e90e0e1dbc7548ee90d7208bc26a887c818700a41dc839d01be030c8f190a681c700a43838b2310120ee4400802d02ce050c054866f0e7e038c30b82eb0d76068c0ce812301be1d6c89780c38052263c4ba83110185048e404850107720fa42a7819105fa15241818b97147a030a071cb2310123aa48c08d31001e13a424d80e480e700b43838073113e038c5918a8481c700a40168073113e1c1c17582b90c1e050c1f48167026e34b423f86851c5a1c5c22b8c1f119e3ec415e80a71012347c6f584b1042a088c0b5820b04120df42b380c11b2901ce01682b90e0e183c35d81370f8e1ea40308fb11c5900b609b86db00e600b41d387351b2234ac3d48186805b04dc02380a902ce050c3618073005a00a41ce80e31472048a071c029073a080a016c02900e61b6c36c86c302ce050c054839d0e0e04dc023802d01c605140e08a2a828b04dc0a2854901be153c7d886c10f52116422a850111510516014839d026e011c091c1c11f15038e01480730d86059c0a180a9073a04dc02380e3041e0e5451540e380520e740e08a0e805b00b430240c38052283451589bd15de25d2016c70702ce050c1f48b7900e61dbc3b886170c2a00b43578739028a176422c84e8805b04dc07185db024620242a080ab0772152405f80c3085a00b20a2c73b0d62185430b87710ede1b6c5bc816701521c1c007820f005228ac1f180e518920a1c7f081452205083e01480730d86059c0a180a9073a04dc0e08046828b030c1718145015507065a48d8f136901ce5bc870703822de410787710c2e1854358807307ba0daa107c02904521b0c0b380a9073a04dc1198167041e28e40548f8a8467004c77c422980521c1c09b82290cca112410786c302ce02a41ce8013008e3be45078ced13e908a638387351efd083e01486c302ce02a41ce81370407011c5068d8f1455079659187fd1b3d0706542866d067a2c8a0a1c0290152059c1ce8013026e050c51581c10d8600a472587cc838300a40b3814313a20d04383881503ca070472e810f091213c472692750d7a1d5400741e58052059c0a1895113a107060148167028627441a08707102a043c244927511aa41b20b3c70702ce203436b8fcf14fe07041d284b5155d07064068fcf03821b5c0b38707026e054c1d6825904a60f7c7ff8615176e406a0e0c6d7101a059c38388b50fc23ccc25a8e26834339546234195947244820b6cc071411050e01480a9073a050c1a08a3902da06545048c07140d06560a1802902da0d0451c80a9073a04dc0238f8b032a21442db8c0713dd06560b6834114721c1c40a80a9026e011c2ca912f0cde409414d8f0a82db0d0440a87070bae35c483485de828702a40a189cd02da02a40a189cd0c1e04dc4e48707008e19bc3328449099633b44e2416d815244bc2658a388287272c4e489c3028319c492d40a981520f740a087070daa182435c8137119e))))) (q (q (q (ReplayFast.packedGroup 6 0xbbc0b986070c222f740078b0905be0f6423883ab0dda45b223bc61303d2324a1d5c31d1b0600f4238900700c61bd41d581f685032fc4140839a88df30344e6432f80320cba0b4c68702d10f3611c83cc87db102489f41fd8cfe07f2176c05d05d901a6175806885e720341f642ef85de0bca088c60b0221118e2b485ae802b15a400a41398ad204e2228c5690b59111e2b4850e808f1634023443f8b0e011a218c589008d10b69078046826b04d4023412b8256011a214c499008d109e2d58046884b15dc023412d825a011a099c133008d108e2bf8046884315ec023440f8af2011a205c493008d101e2d4804687e7174c02343f1893a011a1f3c5cf008d0f8624f804687bf125c02343dd9b8a011a1eac505008d03a63e580e8876b1f2c0098c9a865f0c7c1da4169865e05a21e7c7930b990f367338d1c86f3041c1bc43c188123cc21dbc57320b10eb640683de83eb1f040fa43a787a610a21d2c84501c50cce342833285db054c176439d819230fa091c12302490e5e3498896872b129c43842f385e6123a1c2c061119903e634880f8870703245e64201863e08021bec4bb17890dce3e085c883171a7c0c541d98d320762012c02510250d760308ef686b745cc0714359a2c201d21abc3cf1e0509e618f827882230acc088434d9a0a124212bc68504ad0d0e3468a1c867b1a3424a43378c22430a196c2b517fd0cae18d8cf2864f1c3c6634309863a330a15bc70f1a59087e346894e843b0c7463242178d324ab2108c32f0f190426340810884131a7c84341f3842e038a0eec3350d1d073e3868f8883731b8452d41a78be601d20c4c61303b9059e3038a58829b34cc0474143a3fa028209bd25d011d04c693180b0817f408c071409b9c7a01d200dc01b03fd02366b982e680ab078c021814c8063395402a8309006227340f1830f12ca00341818d830d0e0b9c522870d1ae614bc916889516163d5a02dc143002d015e2c5804680630154184830f12ca1df472a82cb14724a6472a805506120c3c4b282cb0262015c02a8e5506120c3c4b2830300f6010c72c89c3059628e43be8c0d2296272c018808c80af02fc72a81df00b6395402a8309061e25943be8303059628e4606914b1396026c02b40bf80aa0c2472a830f12ca0b2c29789c5001a0c0c843813705fe0ee40b38501001e48b405f80130fe1059e1818e5500aa0c243be830f12ca04dc17f8043059628e403d8e5902ce00c48a5416780aa0c2418789650606395409b8043043a087c0e782b705f904de165813194720034066852f138a3ab44e140559caa0c0c4cb831512c204dc0d3813101b6010c02a814d82521a34831834d19cd04de4cb831512c20b2c72a41319caa078c4cb831500aa258206dc309062a258406d830321720bfc184800d07b62f42086c58f008d02fe72a830306120c3c4b280db017e27340f18d830d0e294c83190b905fe1dcc91683b902de05dc498902d008d02fe184830f12ca036c3be807b001a0c0c05f8137008e059c28084ff139e0bec3e285ff026102fe184830f12ca148c51c8e55060648b4973869313922c744e78839088a1a4c5ea81b91072182406d88970312110405f8d9480ab265c1818e55042247f402a814d245a267c1658209087a07cc086815f8ae6057a086c10d065507ce1658326829b1a7c02182cb03e6168202ac9971caa1a7c1818549004605344d5805502bd05362b081a7029a0cae5d689a4829b265c01185491caa0c0c195815f021b1b5c021869f0c122f5441c806f0372110481d889723121f9405f814d02190cae3f48561064f069c0068bd084230844016922d132e0b1472a899f0596266c1f5899884230c9c02382c500260034195821124590cae0238187234e004c00b9244864f26944cb831512c247f472a8137245a0b2c4cd8b1d133d0b9e34381e30d522d84167c771187d0b164d480e30612274a161c4e518ba1c94142830081271dc430981eb0c22024a15ec60b0c1a0392049c0e5060100a60148092857700a440c4037805200da15cc0290ecd0a1e0148d54850700a43ad427580523c82132c02924c1096601492ae84a700a46c3424f8052460a11cc02922fd08ce014920a845f00a48c342298052475210ac0292289083e0149122841b00a481e4071805201c2105c029107908260148df8840700a41a141ff8052263a0f2c0291419068e01488d8827700a44e841178052159a087c02914490406014881e81c700a451540cf805227ca061c029147502ee01489e2816300a44d340af805225d2050c029143d025e0148a1680e71f5c1e78b010001014601483e90046283451589e30b3a3554014807313c60284265802d23061d6c515807507d2004c0288029141a011c2dc87f107720e6c7bd89a680a300a45068a2b13c616740098023012e1414157876900a2111c09a80c119b901463b482af00a20b3c6fa8a6b019d02860148073141a28ac4f1859d005a01d41f48013004602ec2da85b9008e030c05086f71bea35546eb8a36814300a40098a0d145601cc07180ba80a3141408080510c9602bc0588a6b0142149415e836480a3185c1758db304720aec29a812d06d2014482f40b18c9602bc53580a10a4a0af405841018a0a0abc167876914d602bc2c7849724523e4405840af825a02bc09a40b1962e21d429280b1001d) (q (ReplayFast.packedGroup 6 0x46c31f92d90ad5046e3df80d58dfa16fc3f6402587721dac14f808f0c3608bc0f280af0506027c05880b705460a94531859f004a147204fc3991b0a2cb406382df05c60c74267401d8c3609d405c808f017608bc087802f00ea1efc2fc81e50d860074050824f0052119404f84fd09ee033c08d83b9091204ec1de83bf056a0bc4057828301aa02c41cc8d8502aa133c07bc6a1178103560c28307016e03dc60e827701a90bc606f9013060207fc0e98c528237043c0178075003a0b6204fc02f00ea0074127861b017608bc08d810e803b186c13a80b90176043c017801d013e0bc423f828285e3027c0f2859309f2023c30d822f0a36145c21a845d0d0a02b417f80af016e02c41cc8f6503ee133c0228d770659027e27c80750c3608bc3df85f904721db200ec61b017608bc087802f00ea1efc2fc83270c3609d405c808f0d8600741ea8b8f055e2a643ba8427080e1844031813506ba027c5ee827d1b41007630d80bb04ea043c00e80b083d70ad449c83d903d6080c17c410b87aa042c13e83d9030505fe09d80b10f7e068c3f78521044a1bdc37f817f0ad6073c1bf42258f7e0cfc3c387ee803b0f540a886c90d8e068c3618ec9015e122c05b861b045e0c1c7348bd9003a15ac31086e30a3906b640d83f682a33b24141412183ca02bc2018da08173186c05d822f021e00bc03a87bf04ea1b2436385f903ca068c36182f102a20aec2dc85c10b7e0f5422880b108a6123c05c865b044a048424c876c824313f40d6863910b604841a741ad86ea0d2205cc6dd0be202e448081ad0de5114e0f280750b72093c01484890835114603a810f18fa04ec1dd82d900ea07942dc8157855a11420a8c6c3021e186c13a802f01760bc41a2822f0bf211c40ab80b1092a054424b8337a1323d7434381e31c72039c2298e7f066e039224bc13b00ea0d140f286c303fe05a4057831118fe164442f87e484fb0fcc1f3800e82d30ab418f839b05022fc406f8d5704f9054640d83a30c6e457c24181690fce0544231806103963f845f89060892b01d4067823909ee086e3df876c82af186c11780750f7e17e410d8157064f033c11c8c2882af1bfc37e86f70d921b1c0d186c3092a11ec40d840103fe06cc48085f10cb6055c193868516b63414049800e843701d410d8495092e0f5403a87bf0fee126623d8ec9015e2f2c02581fe892f124c0f2449583ca1b0c247849388fe12462de80ae891f0eec245c13b0913206c241448586060c2c73a80ae8437186c11780cf0472086a241c7e10fbe101c557447f8d0a0bfa23dc1e502763b2c3d780af006a07fa05cc0b90c3608bc28f86211201100640d840088e3043c01780a1175a01d2232c7bf15610bc608782a101620bc463e807500521d7c20dcf2902750eae2cf894485cf033406f82e685e30a8405882a705521d7c03a81e505e204ec1d5841a88a316d415d83d50eea2a641f1c61107c5106e1dd87bf03ca3784794833f0a4216d415d86ff006e0f5420d8a9907c703946d043ab8ebe09aa178c2a118fa02c2173cec7019d046e3df811a85b324f40504223966e033a107c43f2412011a106c5131a4a49542184183986e04bc30980930c220f9c09a882c82ff060c0bf8634839f02c4181820b05ce07fa0bbc2a107761efc3f986a7069100be05d861b04ea00bc070c193024900be30d810f04ea00bc0e7820c805f20343fa880d03ca1b0c0178803100203840bb821481c30d442c9880d01c22c8a017c02f041b064c06740e19d221982017c80d0d86148c40080e111aa003c26c87430cde05dc050869f005e07fa0e7c1e506a2164c2a5810f0f8a17e429182bb03461bdc38a870d0e260284107800f02ae073c6d580990b8607fc22586730aa2193a0e7c61b03ca0d442c9854b045e043c13a81cf0c3a2fe20e7c70d01420d440f2854b041e13fc38a8713001e1bdc2c985f9039e193c05881d30f16298c057402f86a2148c15d8dab0896170c3e285f903ca164c04c86c903461bec01786f702ba193c0ab8550805f0d4427f8523057607940d18d97005e04ea0bbc80d19fe37ec46a8177064e003a0e7c351101a1b243638523057607940d186c3057e2af482480bb027616442f58e43039e01fc10641cf8b860bc20b8cbed0cde1d0c389815d02d714047924155863a0ab43f2922b05be23440db8ea90aa5041614184c480ff1b0c0cf807f020a0f4c28083e3022b0bcc40683ad115a0a72082cdfb00fd02264b6820712d101fe03f8b0f0a021b0c193407f805a067c03f8501056e1fec3fe850107a61dbc30380bf020a119404441058082045205fc6130c220ab418f918920c6060203fc02d033e0ab484c807f02aa181c05f407f820a3b9c4048f9500fe003a0aac19f213200b43618351039e07ac386880902aa3a8c05fc275008243cc05f8d4a82ab0ab434286651d6e088c00782fb02e205ac18182d905aa11441d58155008201bc23d41cf855a0be418f9099039e26444bb80e3051e27920e7c1cf00810eae4fa912501c50bfe22e8c3106f50bf6018879c840f00346224193901a064c2d0419f8162067c4cf8031233626620cfc02301620d0451c879d217e02c40188303102a23541e982fd0bbe081c0b582ff05f6105c0cf829b161e07b217ec3d3102a1c4c40141818c0e06020b9c685055a11dc17e82f92042) (ReplayFast.packedGroup 6 0x167c5314005803a025c03f828301761b0c07b81bf000a181c33d863b086a00fa043c1a901c500fe3b5875703ca145c2c983dd1a15001605c8075021e028449e80b900ea00a400e809701ee071c15f807f050602ec017813b03ca02bc08781a30d860ee41dd808f007e0014071403f971e2cb40a38087023500161dd876b0eae1b2c2ce81a90a3602d404a882510160aac4398005007d03de00e809700fe0a0c0178179017207943b58757021e1b0c7518691014202ec03a86c30c8610d40d480e3127a01d409d83b9077603dc04741a98b3a145a0bcc0b900ea01fc017813b0ed61d5c00e809703ca1b0c0bc869301760a0c7bd859d01620714637864282f30074071802f0276079403f80af0ed6025c36180bb02f202c41508307016e023c11281a9044e2ccc3f2422f884e046a112c0b1017602bc0f2822520761f94113c59114c508960f28a630b22164c34986430c7a110c259876f0c1a04d4023417980fe0a0c05d801d01c602e403a802f02761d7c3b58757012e1b0c0b381c5005205e4794808e82f32e3c7b2859114e902e61a881e502f200bc09d87570176164c05c87cb03f3005c58c808e82f30d4403f80af005e04ec0f282bb068e02ea03fc0bb003a025c03f817903ca04941178227017105e603a86c3003a025c03f8549024a034c014875f0eca05e45a88ea91d1505e600e80970c1a01d4361807f024a079406980a1053e043c3ba86df07a9034e303867f01ba3a6c22e83fa80ff00bc09d829f003a025c0f2810f00fe034c03a81790b260f5481480a1127a0ee41dd9013011e037c61b8c950602182c0f6827b026a0daa0bcc01d04a2034c03a807f005e025c08786c302f208941228249049607e413b42cd87aa40a213bc76b0eae1b0c28b8435197a0b620fcc76b053e1d5c1dc8e752026037c1cd830303fe0c040e98c690a2e21840fc41798ed61d5c0bc422580ea04ec0f282770ebe1b4c112889084ef07940d183b9073602c43b592d9009d0946069807f005e04ec00e81e50d8616741da8075012e043c0588251014246a41cd42519d4606fc06e40d380fe007404b81e501a6089c117c0990161089e3e58cf702ab005c04740d380fe02e60c980e281330c7c170407f81d61d7c3b5829f0eae007404b81e50d86033c15d8099017202c4069807506a2164c28d85170a5202b421a80cd1ee60c7c03f85a681a703ac04c80b90162007401780e30576033c3af876b0eae07943618155171e034c2c8826882ab0aec09d875f0273378404740d38a4e13245c785910a2e10741ca40b9803a038c15d80cf005e04ec3af8765012e079436182a1011e02a403a80b901a60cfc45f84cc81a70a8404780a900ea0aec06781e50bd62fec2c887e520760a94151875f0ed6068c293852901a6214c344844b0142111465e40b9895212bc13440a9901a16841fc8f7e809f013c44986d281330aec067802f0276079408781a30b46209478e808f0f961d7c3b2810f002e01d455386fd015100be3af876b0eca007404b81e5021e1b0c05c80eb017600bc04782a9054202c4088809901c6167456c8155044e08bc06782bb199203345bb813900e908be0f282a101621d7c1a0839b00ea0ee48224227864a04941cd8bf10d2207f47c38e7082ab038c15080b101760554092828101be33ac13e819082ab0d4403a81e50b3a0a8405882a901d61d7c14f876507860b9c21b809107360a041ea827d17e2317c1dc90a105b102463af876b0eca033c15d80910a51026604782a10162044419280bb053e07941d1915f0c6e0b447ac80ad037e1064221832f019e049404c83dd0816101c10740998eae164c61a402f8172007404b81e5021e00bc1a880751eda033c58e80a1069a181c15b402f8d8600bc0f280bb0b2602e47b681250576033c075875f0ed61d9400b807501323ab409cc8bf086e0f3c22640b9803a025c05c8155027106ee15d8bac82ab0c6c071828302aa06ec057875f0eae079405d8c871d5203b606782bb01d906ee0aa82830636034402280bb190e072c0dd839f0f4d072e6858a6f118106ee08b869102ff13cc625415583ca167405d4139817202c407180af0ed6079423380ba81731b0c017808f054202c418d83a30fca164405d82830f4d021e3af876519c101e609a842110610076361861b04ea02e4047801d005f206c6ce4025878e0d8c2068e350822364c3a4401d803a1d7c05c80bb021e00bc03a861b04ea1b2436381e50d86009403c82bf127a05fc05040798d86043c36386c90c3609d401780bb01720074012876b011e08bc0588b8f0b22021c03c8f65015a0c7c141851a80f3023c0588399053e186c087807500f203540a38139063a072c0308463084204d43ba861105b104e60a380150376046e2038062810f02e4047861b04ea1b0c5c78399021e1b1c364802f01760074012829f00ea0b7416f80d5010e031a06ac85710ea0b32043c29f11a20e6416e85910f7e021c203806304a206ec42b83dd084a1e9c04ec5491d160492043c75f160a079203cc079059a021a012c29f011e01d430d810f0772009406a80b1171e0e6418f8d85165a051c16e82df099e0b340cb827900f2027409c840681ab04ec1df83bd07721d7c3b5829f0f7e07940d182a3054a046c092901303fe03540d9861b045e00dc21c847f044e028208dc3bf077a))) (q (q (ReplayFast.packedGroup 6 0x43841804375806246821b3c035015d04be61b8613186e04bc30883d907b60394844854686bb0d744e4404787be011c13fc27f026637d209cc13902750d7650883bb13690d3e1dd922f07810d268f283c0865f38ac43f432d911a1fb42dc89ea864f19c450d4311808e144c218430d8bd60bfe2db85b913ed0be62dc83c085e32dac49889ea85d7286c6068a2285cf043c171c6df01410b864ea831313250b5e0ed852c822702ec27c811285570fc421f429f8d263ed214ac01900fa123411e4291808201d44ae81e4850f0f7c35f427f825a09dc6d9813484f716540f2427787c2185435c4263819e2a9c0f2425f95c6079212ec295071e08c41314251913e183c17586b907e20f841ef83c9001e4104053422d8c1e1c64116424b84961ae2126c6b90a6a092e1ef806284931fb462085ea81b3036454f85408443010c34f8fd304be0882123c4ff0b26152c756851b019a30820c6cb8b031a0e4412e42459956023a081c81505363e7c6ec8102845b0fc435c42278c0e2cba112c3df087d086e096804683b3010c220809503b107e615f830d003507c60cd81e483c340ec1b241c9a4ae2d8c17d41ab838a0c748cc4199826a10c20bcc67b0c0e0bd20bbc31f03e10426303867b108500fe0f280bb0b2600760f28c7f0275001601f807501aa043c002801d06a20d04084416780de11e481f41098176008c05085ff0f8a096207dcd2f019d013e40a87710c1618341a083a70c5e07b402740d5821e007405085ff007e01d41a887c5000a035407181930176008c12c40d58f96079401f807506a202ec2c9802303f204ea05ac31f1f0e0802027c0390601007600e8097007e01d41a886c3197a079421a8023017602ac5f4403f803a025c361803f0c0e013c05880d5016a06fc74b40d5809e0ab405840b5803a001408787bf017600fc02780b1016a023c06a86c3012e02ac0118de50d8603ec21a8cbc81fb3464073832a81f72fe406740d583ca068c36185910b3a038c3f283a302760eec0bc40b5803a013c058803f0176025c0f286c3055e3a8c0df80d5016a16442ce8b8f01c5035627b8de5019d02d600e8097007e181c361867b0c7610d4055871d017502ae14180d30249021e1578399171e035407d814708c5017631e863b120a193425f87db08c601740a381c903320da2027c01d012e013c047803f0c0e043c002867b010e2cbc42182b504ca039c6a8871a810f1fa405d80230f7e033c15d823909ee1fb4352876c809f021c00e8097007e02ec01187e903ca043c0d18007047202d4055859d095e167c02740ab803a025c01f867f010e02ac00e803f0fd2008c003823907aa025c303884301ce0fcc6d040b5857e181c12282490d9a093407187eb0cf6210c0e48c6901ce066423b8d5121960c0c1dc83f5027502ae01f801d012e19fc08781e50b7202ac09d801d012e00fc36180b517be038a05ac6070c76206c32640ab86de05da04ac18d0abd021e00e80970fd200fc04a800b0176008c08780ab016a033c15d812509ee025c36186810c0e1efc0f2863b086a021c3f4800b15d2100205ac3b91231002e3408607047204240f1800b108502ae3df80ab0169002e073800a816b0aec3f840ab812e344c37b8e9a812b00fc00e80970d86181c08781b5012e059c05880bb0f7e35cc387813b03ca078c04a808f056a09947ab8301080602ba04ac3bb1d962cdc0578035019d01e634086070e220784148866b0e8e11a431d403f8176008c3f48005003a025c0f2810f0d86028404a80ab016a01e40dd81ab01c604042ce803f052243a407e403f83ca02ec3f4824f0052043c05081bb012e02ac0d580e3043616743df8dcb07720ad480981d7018e4a9c01f421b812e1a4c03f40fd8d261d3466f8745050a09fc1b38363025a1dc407e41ab87aa21bc349807f035204b409a860b070e18ec1cb84bf087d06a63498431021a109c203838709464aa403184d5052e084a03cc6c3003a025c0028095015602d408780a103520e4c3f28427080e018c0e18385045a46a458f877100f20d920d4c01d012e001404a80ab021e02840dd83d5016a0ad41e3832305f6226c5b982bd01ce039413e81d7001e10a4096845f087e341c21940b5811e00a43f4824f016a106a0bcc7cb0d861644257859f0fca0db41a48247009d02e6071859d050d02d600e8097000a025405580bb03ca02d4071859d01a208a205ac6c3091102ae08780a10bfe1fa412780bb0046119204ac0a1021e007404b81e5012a023c05a81bb0dbe0f5415a8c37114a182c15e88c1026a02ac21883e704fa099454940ab87aa229461b860b026a0ad415e80ab02360b5c05c8dec82370f5415a8c37114a01e443a882d04fa11644aa40f7a0721f8405cc407207502d604a81ff021e02843f4824f0046001400e8097016a2eb404780bb09fa068c0f285bf09f617042a881bb1eda02bc1e386530b6a13ec27e84f5056a068c224841f12aa21ec6748689016212140d58bd8816b17fc10d4095821e001401180bb0fd2093c014801d012e106c3f4824f00020c6c05085ff0fd2093c3df82ad04b21db427a8a97039501fe3068d44807f02c41298c98805f0ed409d400580fe02bc017813b02f207fc18880b903ca061400e80bb0506001405880b717de00fc25784ad0a3100fe03a81e502763dec3b581a3009e) (ReplayFast.packedGroup 6 0x2051c02301b60bf204fc0a30fd5019e01182fd00ce015404f80f7004604840a1409f80ce027c02a89f702820544090842e82a3008c0a1c2e10f39048621286e715b24b8c953829f0ede1f6c090414180ce027c4fb805500460bf43738b8f0b22109c2038935071e018a033c02300ce04bc17e411b87aa0154373869302361dc4064863b08860e1c1cb8427087d046e1ea80550dce06a4349810b01ee32543ba860b057a25545d0812b085a0b0c3a382971a76018c20387e481ef0f5464a82b5186e182c15e813501ee066413e83d9152503de07b87db023504be02a810b001a1b9c09781410b6a0f020a0c3d519a20af464a86e70a8e150434880ff08d6072c32182d5038e08bc3f2412f8732046c5c7410b87aa0b3408480c907e6039c586406780460bf402a8067001a036c085852f0781042e02a806701b600340854121841a083a085c34f0691036e02a86e7004622245c7840702ee035619c879c8147181c33d8c3707ba07a40cb8c310cce05e46b0837e813f270c4f380550046019c47282fd0f7e00343f689db004616ec4eb83d519a204445e9896680cf008c3f5860705fa06fc1de405580aa079405d80670b2613e403a810f05ce027c11c803f0162298c23f80ae807f079403a85b9007e02bc05f803517e205a40f48254813f079405d859309f201d409d8645013e02c453180af08fe07942dc87bf067e1fb445f86fd083d027e0f280750b72027a033c05500ea019c0508097021e035405d81e5027606ec1ea80a30162036c057886f1ac9036e0d18bbd0f91028e02a8075021e019c12780a1005206ec03a813b1e52344c1fb808e80cf019c049c12507aa0542033c055017604ec011806709ea1d7427b80cf0126028c047812f07ce09940c140a3816201d40f283bb06ce0002049c0550176019c27b80a3019d019e02a8097017601d409d80670472028c0588093006a042c0ff87af011d024e05883d503ca04ec05781211dae0f9c13e808f04ca024c0f540a387aa0f8c17d83e707e601b46b9868511c1019e0518055021e01d409d80db07aa37840338395011d036e32280750f7e02ec0f2813b019e036c1e787ed1bc2019c45f86f70dfa023c1dc82b5040603ac00140db80ea027e04f813a8147015415d83d50b6a025c03a813b014602c4097808f077611ea051c05502ad027e6f08067011e0ee404f405580aa279c5088a1b0aae0d6460680a314450366140827c80ab008c0a18055138627244e58f8d0aae0ac44e6879d12fe00c45b583b9213101560a180d9001a0154503814113b9015606c814300aa003406d81418aae466c077c5930f821fc41f785ec81b7036402a814104cd01567ef802313b603bc4c08bd312ce0ca409181e300aa1e740b980da828703640da8143139e2eb44e64143836a0364006802301de3134133855724b6050c8128c2512e209e43768407171e0f020dac02306ba270c4e489cb0aae0ac43ce81b512fd0d761bd835d2336496c18180310cde0ab423b83dd0eea02fc1ba833885f70f5415683e30eea024c13e42039d8e3a0c066844905f6231c101437b81b200341bd83d513c21efc6f087f1135e0e561dc818286f727740118a391fbe1e740da8980813f0ad41cc809e86bb281c4ed81418282281c0068fdf0186261c0dac30306ea00c206cc0d90b7206d4133ca07141227246068fdf04cd06d606c85b9140e17140da89c886a70dec14141b593d6276c0a0cc4d1fbe25b401a898681b303641ae81b51386272c0a089cc836b0d7406c81b50062466c0188023083227720dac35d036a0364011841d06a62f4c92d896f059640921a9c0d906ba06d41ea841d07ea155c1a983b907760e545fb43538aae0d4c7de43f58aae16d488f82ad0eea3ef437c919b062a0c4c4b8862701be141c1fa8546883b27844ef893d07720eec1ca89ae86bb06d406c85b500460d744e18557083a0bf21aec1b507aa03642da841d0062466c011835c883b0f541f1435d97a63b244b341b581b216ec51c89ed036a303488741b58b76275c20e85bb13ae14bc006835d245e3ca429785bb0dee466c18a902f036a25a21bac1e302e50d762dd89d7233640bc34386e481b3008c5058a07084203645048671127a0ee41ae839506e9036621083d5140e276c4e485b5004610ec0188c4d1fbe1e748d0896d130e152433780d888770f542da83e395320ab41f187748843281c51c81a113d6276c210842f80622442210c42106ba3bbc00687ef001a1bdc06189c9062a0c4c4b68987036b02fc0da4425a09222d41174421801a109450383990841109601880c2884328e44ed8aab0cde19dc0fb8986844b101c112441f83ca02ec2c98125019e13dc531800286f71174619837a86cf3b2c1b3441d8062466a133c123130d03de81c80f7084e099a20dc67112dd106677689de881727b433889ee880740943cf41438f3a057c0a1440195563d7c4d043fb85a2080437884451ee50fe662b897886a71efc55140ff8d324a9c0e292e3029e1f641338352807b0c0c33f8607007a395419c873305a2017c07f424b91c6092c0308af087ef0ee41ca43f5885e18621cac2af0729027e6c29099013e133c6f343bf89f210ec2cb424b91c6092a1dec3dd19a10e561cd809e871f071c6d3419987ba066210fcdfb043e14042788080870b06ec087437f856a)) (q (ReplayFast.packedGroup 6 0xd4405d8593004617b40bd8246807f00f400e81e5057604ec1a183510176164c15684f900460d1c057831f017e334422387b4807b007401e803f09a60a0a01fc125007b00f401f805480bb3dcc14e81ed075a104c52e403f855a00fc011879d15560c0c3378f8701fe0ce47cd82d10de20b6a02bc3ad08263c940074055807a00fc01189c313be0ec407f8980807b00fc011803d0f39011e3738046807f00741a88023055a16844068193209200fc4e58a0713ba27b45e9896f063e1f744688463097605c2023c01d101a18bc6fd81150a0100fe00e880d007e011c10f846e808f00744069049032616841568351004631343ce8aab181a0c0c33788d115ea118c25d837d0e860bcc389815d02d625c201fc01d13863f7c606898105e6277a00ec02300aa1b5c023801d00ba04ec0f28075017602c42dc84f90b26298c0578057024a037c26582cb049e028400081ff011e082c15a805f007e025a02fc67303661f0460987f103ea0ee44178301003e2db202bc1e5017601d4011807f012e015c12787eb1b06241413940578f8216e4135808f0c121b5c3f687f10dee0ee402b805e80ff02c40f284f90b26298c057807f049e02b623f823880ff01d40f285930f8216e41b988bf0bd60efc266405d803a011c02a86d70046003403f81250246132c000814d015a00fe304869100ba00fa056c123076d01fe00e806780620eba02fc2b500d2078202bc60900dd00fe2f3860900de40ea00ec04700aa015c0f280750b721f0400e8283024a0e6c1dc84cb049e1fc200ec2ad00aa1b5c01f801d049e08e4451867b023e027a01fc04700ae0074127803f04710076023805700ea079409d801d04d6023a00ec04700ae02ec27c81e50b2601d42dc82ad00460e6428d801d015a140c057405780aa017c8aa805705c22bec6c182ea80bf015436b802300be270c4e48ab324b61e743378067139618241af863b07ca2e3c25f817680cf3e3415889cd1b0625fa02fc0570626017c09191eb1301017e02b8313008e0154011805f0242261c57d805500ae0c4c4c38a071b06068202fc98115f6360c662405780460ebc1418125024611fc1fd90a6808f01540118057008e017c07780f700ce08e4000811b011d019e07780f7008e182436b869300fe2f5431d83dd00de24840e18441072e0fc4213812b0fca019c66683830bbd046e011805500ae011c02f803101de11f407bc3d5114503be02386090dae032413b83e10e161afc490835517aa1cbc567407984e601e435b409f8e0a3e2202fc69106bd015e02a8057027601d405d8097008e023c1dd805f016203bc04f820b03fe360c07b409f808e023c1b780750776027c07bc24f167103be02b81e500ea04ec02a8047011e0eec02f80b11d9602bc2da82bb01b30f546b2409f808e023c1508d8318f607fa02fc05700aa1b5c07b809f0606036415682bb00be0f547138af10eea384c213861500c64774460409f80ae015407b824f00ea04ec023808f0776027c59c40d980ae01d402a80f7049e011c09c409f81ee0ab4023808f07761f0c0f286d70b6a0aec02f83d51c4e2bc43ba8e13084e185407280630a82151c5d091dd040202bc0c284730fde1bdc144874680bf16d415d83d50449015e02a8023001a011c02b89cb135a2acc04f846e80af015402b89e70696284202bc055008e008c02b83bb23f2053417e80470776053407b8bf680af03bc06c855700be057c02f80ef01b2155c02a802319820c4c18a811b0f8630344c4805712dd046e0238c1680bf03bc06c855700460bf407780d90aae0154023802301ee26e43e1879d06260c544c5897100af09e45c283df080e1b5c02f80571bea05bc79240f78dae1c1430784750d72108c207805e81b30154023800d0046281c4da80f70506049409183d50002036404e40f7804601540068047136a027c0d0405f95e2017c112876f049503be02a8047001a008c4ee89af013e277c6068283024a048c1ea80011c26080204fc6d70e0a183c6c186b900020f7c23a840f15e1011e36b827f013e101c1ef804711560f7204fc545056a40ec286836506d20f741ed8231001e018c1f884270435019e1128431084e018a02ac0550dce019c0f28075021e03bc05580a10dbe027a077c067021e01d40f2809f05c6019c0f280bb013e164c27c80550dce008c6378cbc813f019c08780750f7e04ec02a809f011e0eec16c807503ca042c11140db8b3612aa04fc067021e01d402a809f014203dc0dd406780aa1b9c01180670506049409180d307f600c406d85571392261c1d88a0881b7008c043c9811712277a033c0550046019c4ea89e7098a1e74626866f00620b8406d897880cf021c033800d00aa008c077879d007a0be2077c05500ce021c0778023139213143ce8c4d0cde00c4189896d01b6261a077c00d058d036e088821c810f015401180870f3a00c444482e0810f019c01180db010e046c07789cf0243164c2dc8b6b0bda0fbc3ce40ef804616e400686df139a03bc3ce411b810e0154504802305fa272401188890762261a06dc0670f8200344ed85b9010e23943f6408780ce015437380230fd619ec303808705f9019e00680550dce008c0338283024a1a440698123016a03dc000814c814719d44c04067801a008c0338a29014610244dd8c7107da1fc409785b50236) (ReplayFast.packedGroup 6 0x349c3f6864720dd023601f8031060602340fc830f0d3e0a6c04e80ff01ee20541e98c1916e6406464b8c0d12e103fe141818b024903de004803f060600c404681f9013a43cc05680f7180e288a07bc03f060600c404681f9013a0c3c07b818b21d625c207bc00921e600fc046803103f20c3c181809d02da003460680130b3a0a6c34f8971221e01ac12440f58b3a0b0412d40ad80120bda04ec2cf0679023600490f3133e155c200819f135600c4006809d011a0ad40948f04813b11fc0258046811b267c2ab803113360ac4763897b019a42b201fc00921e600fc4ee801908320024092828313ca276c76484cb07aa0a4c4f0403f801200fc50c811d140d00fe00490f3007e00642ab845a807f00245958019050604942ab803f006a283c508822b130d0066004801881070024150815480d70a6c19d822080cf004c1c440378026033c27b8075049e02842fb8edf079e019c12c84f703460a8c1528727006e14ac21c86010899019e009826c80a704b45bc827e809f00141224027802641ba00cd0f30f390056382860f002a205c71640158e0a183c3428e2d1a56115c0f480c907ba2a22009c0130013002400c8027002a093c0c98214804f005401380ad00120f4c6fd4027802a003405780f7016203d40f240158012005400cc2ad06360062012ca39204a131200cc009103610945dd8c7d11a2130c23140158032005407b80b10012206c3738025011e0a84041810f00ce02842ff811280330054004881b0dce009400c8027033e0272013c015011a002440d86e7004e002440d86e7004a03dc00c806b07a617ec66a804f155e12fc029844719290236004881b002a1b9c01280190326023404ec28d1329023600a81930012206c37380250032019c03540838012206c00c8acf1f9e0b24557406b83f21df4035899314464554403406b8efa17844be814d137219d458140678dce002440d80278cf6181c3268cbc804b367400440158012206c00c857300d60094041802707260f1c47e82b500ce3db407b816511420a0c0238e1d082a0a6411e81a51b26432c8b1801505da06b439b8b2f0805020e0048159004f00940c9806b0ae6006478281f90106286c4c99155004d020e2f089b712fa053415840778a920a0c04e8a4301be0c942158e76804b002440d808300ee0e4c1e388fd056a019c0128325011605941808e1d082a067414c823c80ef01ac51c80091036006403b83d3033e2c3c0fc90251571020e0358009005a056403bc573003200044ca89b1135e07e4488406b8ae6002440d801903fe020c0588097000a0ae4035807507a62c3c03b406b83ca03dc046806a81eb16f405d408d8012020c002801903fe01dc24980ba80d703dc0048083021e1efc0f280cf011a023c47e811900d5023607b80090106043c3df82a101f501de5de80a080d702ec2c98b40803301ac00c823905e6085200cc00900321b9c349881b01e9006600c8009053601ac191811513ee0064035800905360c8c08a80ff01ee08cc40d808d221a01dc1d18c030d2e22dc6828af50d3e376203bc077081213fc11d876c822b002440d85a107a636941d3408d80120a6c40d80830e4600b404689e71356286c6fa81a707a21bac1fc40ff80120c8c14d868701fd006600c806b1472008c735800906460a6c07fc009103611b4004881b05d1023636b80091036063a03bc00906460e4c1e38b688033002414d881b03de0c8c07f80a100e201dc563839d011a00641e89019082103fe004832300d6020c08787bf0536206c37c82bb0d3e2dec5578cd916d101ae004881b0326046c03586e70d2622bc0c5811501fd046e004881b158d01ae004818b022a064c141806b00ea26ac50d89790236288a035c193022a047c07f86ef00120a6c34f881b16f62abc035822f0fc503fe004829b0d3e206c5bd8aaf031e337c3f3823f050a22ca035c11f00120a6c34f881b16f62abc14181150ae603fc03589dd13be19c4581406b801213e4191806b16d20ee45b58a07133e3c544b68a8b061e187a08fc00905361a7c40d8b7b035d046e1878bea804b00241c9802480bf017c4d241158d0e002414d881b031211745bd8ea9155e04546b9874b1e1a13c40074115973e3aac6d040ff816202ec24881e481ef002440d84830dde2bd41178ba480d700241918393078e23f415a889b16e63c9c0b2928f0479013621b85eb0bda1334026806a81df34140e440e18f820cb2054c2830f3901fe03f80819a0a333a03fc60f099e3b4c1978de880cf00241e38f2680bf0c3c4b9405d92ce0c3c4cc405785060eba02ac3e10219011e8a9801a807b266427b899a803b13e46dd4009807a007466a8d0302a600b400483510326118c0548d58807b0074070803c807f3b243b78624807b00fc05d801d06a200b408787c5012e011c05085f70012067c0118193015200f40474047803a0d4401f81e50176164c4068cff0b6a17ac27582f3010100fe00e8009004600c401f812502461954853403f8012019a01ec2a104b10026004801d0506134c09240098012064c00e4009807a00fc00e80ff055a20342d0862f0dce22d4004805c807f011c01ec03d007e0aec0f282ad003a0d4405d813b101a18bc1a39049116a0a74057831f0fba015a01fc03d0176033c00e835103ca0aec01f821502760c741a380af003a)))) (q (q (q (ReplayFast.packedGroup 6 0x71c1a84083801600b40d280e30106094c0028169033d07d62ca89da81473d8c05141a5834a07d409441a58106002c0cf8351034a0e047b18cb313b506965598f5481f70ec405340838016067c00a816d041a069406783510576020c38688f9089204946d5408386a200b40878083014217fc07d40a38146311a106c3410015082e22a8dc28313038c0028188838f09ec08141a582da002c1a0847c831307940478595195904b649480e281a719d44af40ab97161a4c1cb860919bd02762d286cb0205021e2228441208244d452f812d222a04d203cc12f1222047a017c5ff02b1002e03c800d01c602c40f280870b2a00bc03c824f002a003400581e5010e038c0b680d2810f01e411c824f0216005203cc09d01c602c40f280790b2a00bc03c809d0176021c00a816d015605440c440ab813a02ec03c81e500ea038c00a80870cf605b414d81890daa02ac105418981c600140e340f781c6165411440d382a200146c74079813a079405880e30176167403c802e818703dc05d4079813a038c0f280bb00ea0054043807902a2083203cc0e303ca02ec00a80790419027604e81a5133e04a44e481890b96276a04ec087002a05b40d2809d000226d406186070f3a15241418e9b08ba01bc43c80d31ae641043b983ff1715027600a816d013906960d281f5a33604ba0d2c087002a06247aa812522aa3a6c37b819a8313021c0b680930f39054613989051d4d027604e879c80f31c1436a825100f23a9a04ec1250506062406e4087802a05b404e8001010e038c058807503ca02ec2ce802f01760794071808f03ea083404781e501c61674050803f834a0fa401f85b902a206641e2815b0bd907d60928f6d0505021e0b6809d010e28245c48986810f02740b68cc102da021a04ec09d01c602c403a81e5017607d47bd813a83eb02ec0f280e3002a03fc0fa804d041b00144ae420b8b72080e2ce80b8809b1b5414d81e501c61674349804d057602e20fac1e501c61674114409d83ea05b402dc1230f3900fe30486d5078e0ad4029803f06d6252c37b86b507ba016c0aa403f80a6252c35d86b9049a09dc11b83f1072200fa026c6d504ba18241e3804d013a321434e8ed3052a41020fdc3d51d42013404e8c85057a4104214845f088610ca04ec3c71eda02720fac16d01fe1e720f9c9ad13720ec44be4153825606145d6815283db00b406541eb86f205420f0cbbf01c5013615a8ea106ae2d8a009c0130099071e0098fc081f7004c07d40b980260922004c0090171070e00482c48377004c5c14051801201420a2c009028906d600481f2810b002404240178012005a0d9c0130999032e00980ca835f00241d241ad802629a20d4c0091a79069e00483fc834b004c60e41a180260f3a0cec00916e1066600988be832f00241304193801209d2093c009024d063e0049050830f00245354185801244420c1c00906b505f600490f282f700249184179801248520b8c00923ed05be004916c82db00248d3416b8012437a0b4c0131e81056e009815a82cb004c73c415f80123c1a0aec0131dbd0566009876c82af004c59b415580261fb20a9c009144d054600987f08203002408040e38012038a0a1c00913a5050600489a8827300244bb412f80122792095c009144104a60048a0e82430024517411f801227d208ec0090b65046e00483b28233002450c411580261f32089c0130f9d040e00987d2814f00244c8406b801226fa02dc5b502190166029836510ea0f2413e83f10219013e004886b132100fe053800e806f002450c90f30d89007e0048186802b040c0048013007e038c05d81e50b3a02c487983e9002a00b402d804e802b002400a824f007e028403a83e9003e079405d80b121e601ac0898037000f062c0034037860602c4057830b03fe16f41ea803700b2002467b80e2806f002400980e30b3a00da089c0090026038c0f282bb019e13dc76f8cf70fe222fc1e783c4802b0024009801f007e01d407180bb03ca167405890f3011a07fc18580af08fe049400a401f801200fc07180bb03ca1674058801f005d040e004803f0276079407180b1017616741da40f78012004c0f28f1f01c500de87980ca803f00fc05d801f024a0d04004803f016202ec00f812521e601d401b824f00d7049414180ff000f3db4003808e806f002400980e303ca167487984cb000a1f3200fc00901c607942ce80b121e6007c0048013005a00141f480e300b6091200fc009002643cc0d180e3012e02c40f283e900d602841278075003e07fc2ce803701ee02bc0c580cf09ee3efc30e851681ef002400980e303ca16740758c9906da0ddc04783c7013b145485240378012004c87981a301c6025c0f283e90142093c03a801f03fe0c8c2ce8037031602bc64c8a63013a0ddc27a8059811e30dc1e38615169d007e00985f70b3a06c40d98673089e019c30185f11066218c4418059086e07ec1e5865b02fa007a035c0090026038c0f2859d016243cc035802d125a013a04ec0090522038a046c323013901ae004801300ea038c0f2859d21e6005606584cb002a033a01fc03f060600c4035899913ba07e404e80ff195d01ae004803f00620c0c0468a19140e268407a81f9061e1a7c14d809d12de284c0c5806b01ee286c40a83d7020503de004801313da281c00690f321f6) (ReplayFast.packedGroup 6 0xcaa00cc0010c0e089c07e401580020ab405f8332802700640958129008e029c33a81af0026006400a803700f101362698000808f00640948047009a04e40b18142809b00040ee80138032004a023c019002a00045bb8341217e033446a8084803300640e6403580020ab40e2821d254e4b8c18e8c9f02de053c47980630a020a5c38984f10425006662380350032000400a8351009a0774023404d8eee00540a28350808f19d44be897f06e2028a01ecf67000100de04c8000806b006401a803f006e19d44b882d3141100de000801901a200fc4c382d312bd00d600a8777068219a200cc015005a00640208351141216540d64019802a00b40208351188e19c401b40158046005401a81430256016c07d4015808e00d400a89c113aa0dc47b189e6802b00d400a80470eee00d400c805d007a1e741d88123080a260201ec0010032011c3bb89af009a166401e405d80021ddc0ea88f50cea00f44bf404d8eee00d40f9402180021b54304827705661dd41ee81bf0041011e65b867d006a00543bb801907aa00c447a866f0cea011c026898112fe3c6c4c3404d8002071497192a703ba063c321816f029e031c08e8310808f00043bb817b12fa00f60de80e8802b1ddc4dc8015139900d600c8035000204ac06880a70cea060a018c3d50c1200c201ac001006a006406889932442288a01ac03d0cf900ce348803f022e01140bf8001007e0114348831b073e211c019860b0882121c26b80350c7500fe000831b0d220ab40888166807b000447a866f003203443bb80b5015100d639e814880633344000401982fa429c0be801900b500be0be91ac804f28248688bd6803303fc00c401f87e213a200dc3271445004e0be8012802b0dc450480a51631004e0958eed023100464e689cb139218a44b2400b857e0002004cd8f022a16644ed40078cfe037474d845d0ac22aa43908b230f55000600086450016001c01881c30276073c0588305060e1c346b981ff00e202bc03a8f57006a0ee411c82bb1f89001e004800b0002001c00d80b1061602bc18180150cf6004404782b5069a41ac23b870f2312118447c4011801202c400a8011000a0782008c001000e0542004c0010016001c0fc819f0016000400381f9008e0034181828d132a0ad4206906b03d246243088332800f08140464001801600040168017033e0d4400380310386094c12f4007801600040168017033e0d440b6800703f20622003c00b060620541e9802d002e0a6c60c841702d6052c0cb80071c762012003c29b102a0d0485f83d70e62177a000c00702da002407180b103ca033c00080af21de02ec05b87a480030024071816d0002094c0614001802a001c00481e5014201d405880e3049e002c0b680110002023c05d8125070a167401f401187d2186c07581e500ea038c0f780b3063202ec09281d310ce167442686791812043c0268bdf011d002612780070012268c4d5899b133e10f40a08a3902da00f48a58aa70c92149a004c0071472002c018824f061e0054004896912da25e44b8800b00222c7402f40118b76002c187813903f21a4c14d86d504060172004c16d0016001c0188015049e00240088121144628444f38af3145203d4017401182da002c0038031002a00240a9800b03f2082401880b303b6005410b816d000e002411e80430d260a6c51c824f0606004415a83c7031a004c00f8a5501c1004e1b181d7208204cc27781348023001c00889df137205e45ef401182da004c46489eb136a282c4ed815d06ee24f40338011013a1a8a009c8a700262c745ba8bde802733dc4eb400983f202cc0ed8693008628e412780091422279c0ce89f70026009c17f8ead1d060c34066844909d607642404013824233dc4e040098daa18240fc86930536325c02180b3042e28e41278009030a04a4095812f00260d140138593007d004e09781db05361ea400985930171002636a81f90d260a6c51c824f001228244ef910f040500260fc869307d228e4004834516ca009c2cc803f0b8e038417889eb0e0605841e24027810e20e2004c6d50c1207e405981db0d260a6c64b8043042e28e43d484c500120a8400980e1003e191c4f5802713b5007e17f85950171004e143892100c60f848c4809480131b540fc8693147226d4917817b0171001e0058303002602c400a8007015e0c2c18381ff02760a6c0e38ea90012007c15a8b6500ee02dc096401f8026079400a800701ee002600580b1015e0c2c0ff83070276079407181a5026e33dc05d4007802602c4005816d03ca01d4071824f060602ec003813b00a200a46e5800907720ad473a400780ea093c00340138016020c0398013135605044cf89610262007c2dc805d125203cc2f6401380e6002c018808307d2093c187897912da04e42dc8595050617b40cc801280e70054041824f001600c402381a507aa0c0c14d81c70d26056c03982bd01ce05a40728441041610a4682800f01ae077c823863b04821ca462441c783b608620b4c0e7057a1b546fa816904ee1aec278823480e70f54039827d0a8d06961e381fa82d31b546fa874682b7115422c8d051909020e0058031049e05b47b6808303163c12041c00b0062062c0fc401382b6004a039c03102da1f5c03981f91329002e041800d02da002c0cf80e3005a005c0478377000a)) (q (ReplayFast.packedGroup 6 0x3c03490a480ab000c7034001817e0002027c3a90001013653d8000809703e4000404994ae0002022c1b90001010e675800080830cac000403f91d20002005c00b071500f619880008077321c00040359f460002019c84b000100be18d8000804f0e840004025818a000200ec2ad0001006e1728000802f0b7c0004015855e0002007c38d0001000e0038003005a005a006c9810cea277a001c003000e0004088806f02ed000e00a8003001a046402a804e801b000c0068001000e006c34280bf001d006e03b90251466000418f800714721974031400d80060004003831f001a19bc8128181001f0bd41ed8f24801b28cc000831f000e0abc51c80931cea080403890e48007003c00a80eb000e048c01282cb198a2aac205801b003a003417880e10b8a06842688271005e000a007c00f023204a40978557000e02b4012c001066a1a1c6f88f5d017e0bba007c001002a1a7c021812300be082418483dd198a1314012800f064e1592007c10102fa003c0654025a1ee19c40bc400f8002001c0068053004a32841dc83db001e0fc45a2810c804b00040038f9109e6001c00680530db20f7c3a1810d0dee16d47434015807e001c03e8f6d002a0092009c00107aa0e341578058800f001c009803d00660ce401386930069009e0008013007a00cc141800700760ce41a18c0d004d00ce0008007007a0114019804102220ab402a801306a20c0c348806f08f20d8426d404580020774020c0070082004c01681a7007a01540be805d06a101060008013068601340208119025619c40934041802600b4548803d8002001c1818013008a07441218001000e00f4020806b00262ddc0668351040e022418b8982808b001c01e80410026018403583510b2a1ddc0f64041807e0004009835100822ddc06680df0252081c08f40418002004c5bb80df007a001c01690bf034e235402d800100260d440e882ad00ee00f400383030ab20b741b68040807b0004009807d150100ce02b89c2803305f406540138026001c00c803300be0b8400082ad0606015419c80bf205e003415b803d199e0c4c1dc852f1f8900ce0008019055a004c003830300660ce473a828117e238e46ab81e91d52037c586806c80670cdc0004019802600640248033002600640248a39008a029c1588118808b004c01180448093012400040198026001c181804b010601ec387810906a6006404d80648033004c0038303009601e400c80608107000415680ee8033004c011801880f300041568e7518be2fc406f83b903d206ec75485b52141018605383170271015e1898980807725bc18a89ca804f25c418a89cc8027004c0038027007601560a18313014d00ee0038013004e0b8401d902f032a00f41898675139900f64bf898707d6260201dc001000e0ce4140839b1aae036401d803d153a02d201ec083007701dc3bb814d16322aca013c013004e048409481710076055c08f40278002008c0098101055a001c181803b1472452c01e80268023004418a841b12e100ee000801302020ab40038303007600f601e92e3254e04440d5816f029e077c08d8297015500ee00382cb00220c5402b896c805f19c432483cc804f009c338802e80270004009812b000e00ec09c8317014e034408c8671004606d48a5403b802600fc000803b204a060a020c7770205004e009804100660152020c001002628e406882eb0002004c02080d100fa28e4003806105fe16540458057124a03c445d406194722d1a020c041002600cc020801300ab28e404140418002004c51c80d1168e0004068801314720bac000801301a201f400383031472015402083df00c21a7c14d86d900f20b5c1908086811727bc4f6862912d10156000801301a201f4003830314720154020c0410eee032c4ae8caf21ed015602a83e107e2021e00082ad06ae0b5c44c832a80ab00041cf8055010e083c53d408780020ab40d4407d80760002023c3d500fa0f9c1f8810d0556061c0a38b7920d9004e0008013000e0c0c0238083007e321c75481ca810b1a446c040838eee40948a5406b930e0c5c4b640478026000415683570102034414d869f008e01dc5a38777019601ac03c408180022d8c195407989e21c243a3406b8eee0a2a02bc97112f225bc7c68966808f00040c5815b0d3e034415683570eee0f5413e854701ce003c278801f008e13840658591087d011e000801f05361d1c274815f096e10a410890612431007e384801e80270a0c000800d0736037c675819122aa0ee45a24007808e01e4009808100d6001c02b406b80260204023812100d6003409780830286244408f8b7d1d35020e00080470102004c097820503fa029c14781388103011c097817d198204a203bc59903e901b6000839b17e207a403680c1236d01ce000831b055a00e4116808080ab00041ee81b7156900e6000831b055a08b4682832b0e56495c0e4808b03d2003c1ee803902ea0152038c3e701b1019e000860708f1018e02081ac80bf00040f1831d02e501760e08c5480b71c346cb40478cfa004c23f81cc808b000401b80150032045c34282ad063611dc020811306da011c022825703cd011e0fb8000806f000434282ad063611dc3078bb3056e0bd422b8039065500660008685055a0c6c23b801508ba132c025801900820024474853d07ce) (ReplayFast.packedGroup 4 0x25740838f630da2002c09f81648023003c001807503ca028412780070336000c04785b90e02000c04b8007001a07aa007c003000e01d40f2800f01761674001801100a6004c0248059019d004600c8006801f001c0068003011e079405080970bee05f403a824f0176167400781ff036200440678125057613dc0ac815d0786066415482a7027a0eac04840118006001c00781e5017616740be80cb005e0074008804301023414020826f007d00463848046801f000c00381e5017616740be824f00fa03fc05780ed000e00740be815b06ae09f404084f1003e032a006c0030345001e07180038006001c09c805d001d001e0038003050600443bb804d01a9001e00880030506001c19c8b34800f0044003800d002e19bc0018015005e2ca423b803e8023004402f800c8023001c015800d8022005c0018007001a04e40958675014e00cc007c143189a04ba006c00f000600ec19c8b35002e003400190570ab6034a01dc0110096001a007c011001e000c0e640358c160212008c03500ba004459a801700aa19c482b4035802e0464338812a8023005c0018010802f000c082400f8606000c01d8007002a003c0198017006a3e5c90c804e809b001c0078003005e00d4026803b09ba2ca202ec007001e000c32c804c80b30ee40ab40578c1e))) (q (q (ReplayFast.packedGroup 3 0x1c00181e5005e007404b80bb001600046058ecd021e01cc5bc807f004a009c00d400b800e000c0058351005a0014004c0230011003e00281148017000c005813b001e01d412781e500a216e401481548017000c003800f00ea093c005802903e1002e005800f0006001c36a860901761664011869100de00d40228839019200f421a82830179003e001800f002201d2007c00300261bdc0078075000e000c13140138042002a007c00300ea003c008c00503ca000c003895d0175003e018800b8006001c005800d827607940be80bb00a21674065400b800e0034001800f07d2025c03a81e50b2a16e400883450176) (ReplayFast.packedGroup 2 0x1c03a80bb00123a34001800b000219ec03386c3000a09cc382809f00ae1ea2004c00b0216000600680010012001a006c003001a04ec0288192801b001c001800d017600042cc802302290036001800b006e064a000c00700060034001800706a201d404b80bb001607940008ecd021e00e4361895c8003)) (q (ReplayFast.packedGroup 1 0xc000813b0176008c0f280510b3a003a000c00b00b6000c00380bb03ca167401180750002033c11c82bb024a13dc0cc81a104d2036c0d940018006) (ReplayFast.packedGroup 0 0xe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458313 : (runProg 6 (evenMask 217) (s2458313,get4 s2458313 0) p2458313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  intro h64 h91 h100 h106 h112 h120 h122 h123 h125 h181
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have good : Claims4 f s2458313 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3258 u123 123) u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z978,Z4137,Z978,Z978⟩,Z1617,(R u57 Z2503 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3689,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1153 71),(R u100 Z1848 100),Z2677⟩,⟨⟨Z557,Z3960,Z557,Z557⟩,(R (R u91 Z1374 91) u123 123),(R u57 Z2078 57),Z2823⟩,⟨⟨Z752,(R Z4037 u106 106),Z752,Z752⟩,Z1494,Z2315,(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3317,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1003,Z4156,Z1003,Z1003⟩,(R u1 Z1656 1),Z2560⟩,⟨⟨(R u65 Z403 65),Z3898,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 Z1223 57),(R Z1900 u69 69),(R u100 Z2693 100)⟩,⟨⟨(R Z602 u5 5),Z3978,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1405 91),(R Z2143 u170 170),Z2849⟩,⟨⟨(R u65 Z834 65),Z4056,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1519,Z2343,(R (R Z3077 u64 64) u188 188)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3380,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1055 u69 69),(R u100 Z1722 100),(R Z2592 u122 122)⟩,⟨⟨Z450,Z3919,Z450,Z450⟩,Z1272,(R u70 Z1950 70),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z661 70),Z3998,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1421,(R Z2219 u123 123),(R u120 Z2903 120)⟩,⟨⟨Z882,Z4089,Z882,Z882⟩,Z1549,Z2392,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3517,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1103 70),Z1784,Z2636⟩,⟨⟨(R u91 Z512 91),Z3937,(R u91 Z512 91),(R u91 Z512 91)⟩,(R Z1319 u122 122),(R u71 Z2000 71),Z2786⟩,⟨⟨(R u7 Z703 7),Z4016,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1471,(R u100 Z2258 100),(R u57 Z2923 57)⟩,⟨⟨Z931,(R Z4118 u106 106),Z931,Z931⟩,Z1576,(R Z2431 u112 112),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3263 u123 123) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,(R Z4141 u112 112),Z982,Z982⟩,Z1624,(R u121 Z2519 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3773,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1163,Z1852,(R u100 Z2681 100)⟩,⟨⟨Z566,(R Z3964 u112 112),Z566,Z566⟩,Z1388,(R u121 Z2106 121),(R u120 Z2835 120)⟩,⟨⟨Z766,Z4041,Z766,Z766⟩,Z1500,(R Z2325 u125 125),(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3321,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1032,Z4161,Z1032,Z1032⟩,(R u65 Z1676 65),(R Z2566 u178 178)⟩,⟨⟨(R u65 Z412 65),Z3903,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1235 57),(R u6 Z1921 6),Z2707⟩,⟨⟨Z612,Z3982,Z612,Z612⟩,(R u91 Z1409 91),(R Z2193 u171 171),(R u120 Z2887 120)⟩,⟨⟨Z845,Z4061,Z845,Z845⟩,Z1525,Z2363,Z3098⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3386,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1073 6),Z1746,Z2600⟩,⟨⟨(R Z472 u106 106),(R Z3923 u112 112),(R Z472 u106 106),(R Z472 u106 106)⟩,(R Z1292 u154 154),(R u7 Z1965 7),Z2760⟩,⟨⟨(R u70 Z670 70),Z4002,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1450 u157 157),Z2223,(R u120 Z2909 120)⟩,⟨⟨Z892,(R Z4094 u112 112),Z892,Z892⟩,Z1562,Z2398,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3602,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1120 7),(R u100 Z1826 100),(R Z2644 u123 123)⟩,⟨⟨Z522,Z3944,Z522,Z522⟩,(R u91 Z1350 91),Z2005,(R u120 Z2791 120)⟩,⟨⟨(R u71 Z720 71),Z4022,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1479 u125 125),Z2276,(R u57 Z2927 57)⟩,⟨⟨(R u91 Z939 91),Z4123,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1587,Z2439,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z3295 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z988,(R Z4146 u112 112),Z988,Z988⟩,Z1635,(R u121 Z2528 121)⟩,⟨⟨Z368,Z3810,Z368,Z368⟩,(R u120 Z1196 120),Z1881,(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z576,Z3968,Z576,Z576⟩,Z1392,Z2126,(R u120 Z2839 120)⟩,⟨⟨(R Z789 u112 112),Z4046,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1510,Z2329,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3352,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1039,(R u65 Z1684 65),Z2577⟩,⟨⟨Z431,Z3907,Z431,Z431⟩,(R u121 Z1251 121),(R u70 Z1935 70),Z2733⟩,⟨⟨Z619,Z3988,Z619,Z619⟩,Z1413,Z2198,(R u120 Z2892 120)⟩,⟨⟨Z858,Z4080,Z858,Z858⟩,Z1530,(R (R Z2378 u106 106) u112 112),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3422,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1089 70),(R Z1769 u36 36),(R Z2618 u179 179)⟩,⟨⟨Z481,Z3927,Z481,Z481⟩,Z1300,(R u7 Z1977 7),Z2771⟩,⟨⟨(R u70 Z677 70),Z4006,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1456,Z2229,(R u57 Z2915 57)⟩,⟨⟨Z897,Z4099,Z897,Z897⟩,(R u91 Z1566 91),Z2420,(R (R Z3181 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3633,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1130 7),(R u100 Z1832 100),Z2649⟩,⟨⟨Z533,Z3948,Z533,Z533⟩,(R u91 Z1356 91),(R u120 (R u100 Z2043 100) 120),Z2796⟩,⟨⟨(R u71 Z727 71),Z4026,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1485,(R Z2300 u173 173),(R u121 Z2943 121)⟩,⟨⟨Z955,Z4127,Z955,Z955⟩,Z1599,(R (R Z2460 u64 64) u176 176),(R (R Z3234 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3303,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z999,Z4151,Z999,Z999⟩,Z1639,Z2537⟩,⟨⟨(R u1 Z379 1),Z3866,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u120 Z1204 120),Z1889,(R u100 Z2689 100)⟩,⟨⟨Z580,Z3974,Z580,Z580⟩,(R Z1400 u27 27),(R Z2139 u170 170),Z2844⟩,⟨⟨(R u65 Z826 65),(R Z4052 u106 106),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1514,Z2335,(R (R Z3073 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3373,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1048,Z1701,Z2586⟩,⟨⟨Z440,Z3913,Z440,Z440⟩,(R u121 (R u91 Z1258 91) 121),(R u70 Z1944 70),(R Z2747 u125 125)⟩,⟨⟨(R Z628 u69 69),(R Z3994 u106 106),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1417,Z2209,(R u120 Z2899 120)⟩,⟨⟨Z875,Z4084,Z875,Z875⟩,Z1534,Z2385,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3445,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1097 70),(R u100 Z1777 100),Z2626⟩,⟨⟨Z504,Z3933,Z504,Z504⟩,Z1309,(R u71 Z1993 71),(R u120 Z2782 120)⟩,⟨⟨(R u7 Z691 7),Z4012,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1462,Z2236,(R u57 Z2919 57)⟩,⟨⟨Z925,(R Z4114 u106 106),Z925,Z925⟩,(R u91 Z1571 91),Z2425,Z3199⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3642,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1146 71),(R u100 Z1837 100),(R (R Z2673 u36 36) u56 56)⟩,⟨⟨(R Z551 u140 140),Z3954,(R Z551 u140 140),(R Z551 u140 140)⟩,(R (R u91 Z1370 91) u123 123),(R u57 Z2070 57),Z2817⟩,⟨⟨Z735,Z4031,Z735,Z735⟩,Z1490,Z2307,(R u57 Z2948 57)⟩,⟨⟨(R Z973 u148 148),(R Z4132 u112 112),(R Z973 u148 148),(R Z973 u148 148)⟩,(R (R Z1612 u64 64) u160 160),(R u57 Z2493 57),Z3245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3259 u123 123) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z979,Z4138,Z979,Z979⟩,Z1618,(R u57 Z2505 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3690,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1155 71),(R u100 Z1849 100),(R u120 Z2678 120)⟩,⟨⟨Z560,Z3961,Z560,Z560⟩,Z1375,(R u57 Z2080 57),Z2824⟩,⟨⟨Z755,Z4038,Z755,Z755⟩,Z1496,Z2317,(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3318,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1004,Z4157,Z1004,Z1004⟩,(R u65 Z1670 65),(R Z2562 u178 178)⟩,⟨⟨(R u65 Z405 65),Z3900,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1225 57),(R Z1901 u69 69),Z2700⟩,⟨⟨Z607,Z3979,Z607,Z607⟩,(R u91 Z1406 91),Z2170,Z2850⟩,⟨⟨(R u65 Z835 65),Z4057,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1520,Z2345,(R (R Z3078 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3382,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1056 u69 69),Z1725,(R Z2593 u122 122)⟩,⟨⟨Z453,Z3920,Z453,Z453⟩,Z1283,(R u70 Z1951 70),Z2753⟩,⟨⟨(R u70 Z664 70),(R Z3999 u112 112),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1427,(R Z2220 u123 123),(R u120 Z2906 120)⟩,⟨⟨Z884,(R Z4091 u106 106),Z884,Z884⟩,Z1550,Z2393,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3546,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1105,Z1786,Z2639⟩,⟨⟨Z513,Z3938,Z513,Z513⟩,(R Z1320 u122 122),(R u71 Z2002 71),Z2787⟩,⟨⟨(R u7 Z706 7),Z4018,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1476 u125 125),Z2259,(R u57 Z2924 57)⟩,⟨⟨(R u91 Z933 91),(R Z4120 u106 106),(R u91 Z933 91),(R u91 Z933 91)⟩,(R u91 Z1578 91),(R Z2432 u112 112),(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3291,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z983,(R Z4142 u112 112),Z983,Z983⟩,Z1626,(R u121 Z2522 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3793,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1187 u56 56),(R Z1875 u5 5),Z2682⟩,⟨⟨Z569,Z3965,Z569,Z569⟩,Z1389,(R u121 Z2107 121),(R u120 Z2836 120)⟩,⟨⟨Z771,Z4042,Z771,Z771⟩,Z1502,(R Z2326 u125 125),(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3327,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1034,Z4165,Z1034,Z1034⟩,(R u65 Z1679 65),Z2570⟩,⟨⟨Z417,Z3904,Z417,Z417⟩,(R Z1237 u27 27),(R u6 Z1923 6),Z2729⟩,⟨⟨Z613,Z3983,Z613,Z613⟩,(R u91 Z1410 91),(R Z2194 u171 171),(R u120 Z2888 120)⟩,⟨⟨Z847,Z4062,Z847,Z847⟩,Z1526,Z2365,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3390,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1076 6),Z1760,Z2606⟩,⟨⟨(R Z473 u106 106),(R Z3924 u112 112),(R Z473 u106 106),(R Z473 u106 106)⟩,(R Z1293 u154 154),(R u7 Z1967 7),Z2761⟩,⟨⟨(R u70 Z673 70),Z4003,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1451 u157 157),Z2224,(R u120 Z2910 120)⟩,⟨⟨Z894,Z4095,Z894,Z894⟩,Z1563,Z2399,Z3158⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3610,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1126 7),(R u100 Z1827 100),(R Z2645 u123 123)⟩,⟨⟨Z527,Z3945,Z527,Z527⟩,(R u91 Z1351 91),Z2011,(R u120 Z2792 120)⟩,⟨⟨(R u71 Z721 71),Z4023,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1480 u125 125),Z2280,(R u57 Z2928 57)⟩,⟨⟨(R u91 Z942 91),(R Z4124 u112 112),(R u91 Z942 91),(R u91 Z942 91)⟩,Z1588,(R (R Z2456 u64 64) u176 176),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3297,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,Z4147,Z989,Z989⟩,Z1636,(R u121 Z2529 121)⟩,⟨⟨(R u1 Z373 1),Z3817,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u120 Z1198 120),Z1883,(R u120 Z2686 120)⟩,⟨⟨Z577,Z3969,Z577,Z577⟩,Z1393,Z2130,(R u120 Z2840 120)⟩,⟨⟨(R Z790 u112 112),Z4047,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1511,Z2330,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3353,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1041,Z1687,Z2579⟩,⟨⟨Z433,Z3908,Z433,Z433⟩,(R u121 Z1252 121),(R u70 Z1938 70),Z2738⟩,⟨⟨Z622,Z3989,Z622,Z622⟩,Z1414,Z2200,(R u120 Z2893 120)⟩,⟨⟨Z860,Z4081,Z860,Z860⟩,Z1531,(R (R Z2381 u106 106) u112 112),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3424,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1091 70),(R u100 Z1773 100),(R Z2620 u179 179)⟩,⟨⟨(R Z495 u27 27),Z3928,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1301,(R u7 Z1978 7),(R Z2779 u56 56)⟩,⟨⟨(R u70 Z679 70),Z4009,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1457,Z2230,(R u57 Z2916 57)⟩,⟨⟨Z898,Z4100,Z898,Z898⟩,(R u91 Z1567 91),Z2421,(R Z3183 u190 190)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3635,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1139 71),(R u100 Z1833 100),Z2651⟩,⟨⟨Z539,Z3951,Z539,Z539⟩,(R u91 Z1360 91),(R u120 (R u100 Z2049 100) 120),Z2797⟩,⟨⟨(R u71 Z729 71),Z4027,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1486,Z2303,(R u121 Z2944 121)⟩,⟨⟨Z963,Z4129,Z963,Z963⟩,(R Z1608 u160 160),(R (R Z2461 u64 64) u176 176),(R (R Z3235 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z3305 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1000,Z4152,Z1000,Z1000⟩,Z1640,Z2541⟩,⟨⟨(R u65 Z396 65),Z3868,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u120 Z1207 120),Z1890,(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z590,Z3975,Z590,Z590⟩,(R u91 Z1402 91),(R Z2140 u170 170),Z2845⟩,⟨⟨(R u65 Z828 65),Z4053,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1516,Z2340,(R (R Z3074 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3375,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1051 u69 69),Z1710,(R Z2588 u122 122)⟩,⟨⟨Z442,Z3914,Z442,Z442⟩,(R u121 Z1260 121),(R u70 Z1946 70),(R Z2748 u125 125)⟩,⟨⟨Z633,Z3995,Z633,Z633⟩,Z1418,Z2211,(R u120 Z2900 120)⟩,⟨⟨Z876,Z4085,Z876,Z876⟩,Z1538,Z2388,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3446,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1099 70),(R u100 Z1778 100),Z2627⟩,⟨⟨(R u91 Z506 91),Z3934,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1312,(R u71 Z1994 71),(R u120 Z2783 120)⟩,⟨⟨(R u7 Z694 7),Z4013,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1465,Z2239,(R u57 Z2920 57)⟩,⟨⟨(R u91 Z926 91),(R (R Z4115 u106 106) u112 112),(R u91 Z926 91),(R u91 Z926 91)⟩,(R u91 Z1572 91),Z2427,Z3200⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3644,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1148 71),(R u100 Z1839 100),(R u120 Z2674 120)⟩,⟨⟨(R Z552 u140 140),(R Z3957 u106 106),(R Z552 u140 140),(R Z552 u140 140)⟩,(R (R u91 Z1371 91) u123 123),(R u57 Z2072 57),Z2819⟩,⟨⟨Z739,Z4032,Z739,Z739⟩,Z1491,Z2309,(R u57 Z2949 57)⟩,⟨⟨(R Z975 u148 148),Z4133,(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R Z1613 u64 64) u160 160),(R u57 Z2496 57),Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3260 u123 123) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z980,Z4139,Z980,Z980⟩,Z1622,Z2511⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3696,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1156 71),(R u100 Z1850 100),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z561,Z3962,Z561,Z561⟩,Z1386,(R u121 Z2102 121),(R u120 Z2833 120)⟩,⟨⟨Z758,Z4039,Z758,Z758⟩,Z1497,Z2320,(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3319,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1019,Z4159,Z1019,Z1019⟩,(R u65 Z1673 65),(R Z2563 u178 178)⟩,⟨⟨(R u65 Z409 65),Z3901,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1226 57),Z1905,Z2701⟩,⟨⟨Z609,Z3980,Z609,Z609⟩,(R u91 Z1407 91),Z2181,Z2858⟩,⟨⟨(R u65 Z837 65),Z4058,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1522,Z2346,Z3095⟩⟩,⟨⟨⟨Z188,Z3384,Z188,Z188⟩,Z1057,(R u100 Z1731 100),Z2594⟩,⟨⟨Z459,Z3921,Z459,Z459⟩,(R Z1290 u154 154),Z1952,Z2758⟩,⟨⟨(R u70 Z667 70),(R Z4000 u112 112),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,(R Z2221 u123 123),(R u120 Z2907 120)⟩,⟨⟨Z886,Z4092,Z886,Z886⟩,(R Z1555 u27 27),Z2394,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3553,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1110,Z1789,(R Z2641 u123 123)⟩,⟨⟨(R u91 Z516 91),Z3942,(R u91 Z516 91),(R u91 Z516 91)⟩,(R Z1321 u122 122),(R u71 Z2003 71),Z2788⟩,⟨⟨(R u71 Z714 71),Z4019,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1477 u125 125),(R u100 Z2269 100),(R u57 Z2925 57)⟩,⟨⟨(R u91 Z935 91),(R Z4121 u106 106),(R u91 Z935 91),(R u91 Z935 91)⟩,(R u91 Z1579 91),(R Z2433 u112 112),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z3292 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z984,(R Z4144 u112 112),Z984,Z984⟩,Z1627,(R u121 Z2523 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3797,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u120 Z1193 120),Z1879,(R u100 Z2683 100)⟩,⟨⟨Z574,Z3966,Z574,Z574⟩,Z1390,(R u121 Z2109 121),(R u120 Z2837 120)⟩,⟨⟨Z777,Z4043,Z777,Z777⟩,Z1508,(R Z2327 u125 125),(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3328,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1035,Z4166,Z1035,Z1035⟩,(R u65 Z1681 65),Z2571⟩,⟨⟨Z421,Z3905,Z421,Z421⟩,(R u121 (R u91 Z1246 91) 121),(R u6 Z1924 6),Z2730⟩,⟨⟨Z616,Z3984,Z616,Z616⟩,(R u91 Z1411 91),(R Z2195 u171 171),(R u120 Z2889 120)⟩,⟨⟨Z854,Z4077,Z854,Z854⟩,Z1528,(R (R Z2376 u106 106) u112 112),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3415,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1077 6),Z1763,(R Z2615 u179 179)⟩,⟨⟨Z474,Z3925,Z474,Z474⟩,(R Z1294 u154 154),(R u7 Z1968 7),Z2762⟩,⟨⟨(R u70 Z674 70),Z4004,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1453 u157 157),Z2226,(R u120 Z2911 120)⟩,⟨⟨Z895,Z4096,Z895,Z895⟩,Z1564,Z2401,(R (R Z3179 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3613,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1127 7),(R u100 Z1828 100),(R Z2646 u123 123)⟩,⟨⟨Z528,Z3946,Z528,Z528⟩,(R u91 Z1353 91),(R (R Z2034 u36 36) u56 56),(R u120 Z2793 120)⟩,⟨⟨(R u71 Z723 71),(R Z4024 u112 112),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1481,(R Z2297 u173 173),(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z947,Z4125,Z947,Z947⟩,Z1590,(R (R Z2458 u64 64) u176 176),(R (R Z3232 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z3299 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z994,Z4148,Z994,Z994⟩,Z1637,(R u121 Z2531 121)⟩,⟨⟨(R u1 Z376 1),Z3823,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1200,Z1884,(R u100 Z2687 100)⟩,⟨⟨Z578,Z3970,Z578,Z578⟩,Z1394,Z2135,(R u120 Z2841 120)⟩,⟨⟨(R u65 Z821 65),Z4049,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1512,Z2332,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3359,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1043,Z1693,Z2580⟩,⟨⟨Z434,Z3911,Z434,Z434⟩,(R u121 (R u91 Z1255 91) 121),(R u70 Z1940 70),Z2742⟩,⟨⟨Z625,Z3990,Z625,Z625⟩,Z1415,Z2201,(R u120 Z2896 120)⟩,⟨⟨Z863,(R Z4082 u112 112),Z863,Z863⟩,Z1532,Z2382,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3425,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1093 70),(R u100 Z1774 100),Z2623⟩,⟨⟨(R Z500 u27 27),Z3929,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1306,(R u71 Z1988 71),(R u120 Z2780 120)⟩,⟨⟨Z682,Z4010,Z682,Z682⟩,Z1459,Z2233,(R u57 Z2917 57)⟩,⟨⟨Z902,Z4101,Z902,Z902⟩,Z1569,Z2422,(R (R Z3184 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3639,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1142 71),(R u100 Z1835 100),Z2656⟩,⟨⟨(R Z549 u140 140),Z3952,(R Z549 u140 140),(R Z549 u140 140)⟩,(R u91 Z1362 91),Z2064,Z2804⟩,⟨⟨(R u71 Z730 71),Z4029,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1487,Z2304,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z967,Z4130,Z967,Z967⟩,(R (R Z1609 u64 64) u160 160),Z2488,(R (R Z3236 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u120 Z3308 120),Z35,Z35⟩,⟨Z1001,Z4153,Z1001,Z1001⟩,(R u1 Z1644 1),Z2553⟩,⟨⟨(R u65 Z399 65),Z3896,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1210,Z1892,(R u120 Z2691 120)⟩,⟨⟨Z599,Z3976,Z599,Z599⟩,(R u91 Z1403 91),(R Z2141 u170 170),Z2846⟩,⟨⟨(R u65 Z830 65),Z4054,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1517,Z2341,(R (R Z3075 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3376,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1053 u69 69),(R Z1716 u36 36),(R Z2589 u122 122)⟩,⟨⟨Z443,(R Z3917 u106 106),Z443,Z443⟩,(R u121 Z1261 121),(R u70 Z1947 70),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z635 6),Z3996,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1419,Z2214,(R u120 Z2901 120)⟩,⟨⟨Z878,Z4087,Z878,Z878⟩,Z1543,Z2389,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3469,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1100 70),(R u100 Z1780 100),Z2632⟩,⟨⟨Z507,Z3935,Z507,Z507⟩,(R Z1317 u122 122),(R u71 Z1997 71),Z2784⟩,⟨⟨(R u7 Z695 7),Z4014,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1466,Z2242,(R u57 Z2921 57)⟩,⟨⟨Z928,(R Z4116 u106 106),Z928,Z928⟩,(R u91 Z1573 91),(R Z2429 u112 112),Z3204⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3651,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1150 71),(R u100 Z1846 100),Z2675⟩,⟨⟨(R Z553 u140 140),(R Z3958 u106 106),(R Z553 u140 140),(R Z553 u140 140)⟩,(R (R u91 Z1372 91) u123 123),(R u57 Z2074 57),Z2820⟩,⟨⟨Z746,Z4034,Z746,Z746⟩,Z1492,Z2311,(R u57 Z2950 57)⟩,⟨⟨(R Z976 u148 148),Z4134,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1615,(R u57 Z2497 57),Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3262 u123 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z981,(R Z4140 u112 112),Z981,Z981⟩,Z1623,(R u121 Z2516 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3756,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1158,(R u100 Z1851 100),(R u120 Z2680 120)⟩,⟨⟨Z563,(R Z3963 u112 112),Z563,Z563⟩,Z1387,(R u121 Z2104 121),(R u120 Z2834 120)⟩,⟨⟨Z760,(R Z4040 u112 112),Z760,Z760⟩,Z1499,(R Z2323 u125 125),(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3320,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1027 u5 5),Z4160,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1675 65),(R Z2565 u178 178)⟩,⟨⟨(R u65 Z411 65),Z3902,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1234 57),(R u6 Z1918 6),Z2704⟩,⟨⟨Z610,Z3981,Z610,Z610⟩,(R u91 Z1408 91),(R Z2191 u171 171),(R u120 Z2886 120)⟩,⟨⟨Z840,Z4060,Z840,Z840⟩,Z1523,Z2348,Z3097⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3385,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1067 6),(R Z1744 u106 106),Z2595⟩,⟨⟨(R Z469 u106 106),Z3922,(R Z469 u106 106),(R Z469 u106 106)⟩,(R Z1291 u154 154),Z1958,Z2759⟩,⟨⟨(R u70 Z668 70),Z4001,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1431,(R Z2222 u123 123),(R u120 Z2908 120)⟩,⟨⟨Z889,Z4093,Z889,Z889⟩,(R u91 Z1561 91),Z2396,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3585,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1116 7),Z1798,(R Z2642 u123 123)⟩,⟨⟨(R u91 Z519 91),Z3943,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u91 Z1349 91),(R u71 Z2004 71),(R u120 Z2790 120)⟩,⟨⟨(R u71 Z717 71),(R Z4021 u106 106),(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1478 u125 125),(R (R Z2272 u106 106) u112 112),(R u57 Z2926 57)⟩,⟨⟨Z937,(R Z4122 u106 106),Z937,Z937⟩,Z1584,Z2436,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3294,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,(R Z4145 u112 112),Z986,Z986⟩,Z1634,(R u121 Z2525 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3799,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1194,Z1880,(R u120 Z2684 120)⟩,⟨⟨Z575,Z3967,Z575,Z575⟩,Z1391,(R Z2112 u106 106),(R u120 Z2838 120)⟩,⟨⟨(R Z787 u112 112),Z4045,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1509,(R Z2328 u125 125),(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3351,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1037,Z4167,Z1037,Z1037⟩,(R u65 Z1682 65),Z2573⟩,⟨⟨Z424,Z3906,Z424,Z424⟩,(R u121 Z1249 121),(R u6 Z1925 6),Z2732⟩,⟨⟨Z618,Z3987,Z618,Z618⟩,Z1412,(R Z2196 u171 171),(R u120 Z2890 120)⟩,⟨⟨Z856,(R Z4079 u106 106),Z856,Z856⟩,Z1529,(R (R Z2377 u106 106) u112 112),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3417,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1086 70),(R Z1768 u36 36),(R Z2616 u179 179)⟩,⟨⟨Z478,Z3926,Z478,Z478⟩,(R Z1295 u154 154),(R u7 Z1976 7),Z2770⟩,⟨⟨(R u70 Z676 70),Z4005,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1454 u157 157),Z2227,(R u57 Z2914 57)⟩,⟨⟨Z896,Z4097,Z896,Z896⟩,(R u91 Z1565 91),Z2419,(R (R Z3180 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3632,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1129 7),(R u100 Z1830 100),Z2647⟩,⟨⟨Z532,Z3947,Z532,Z532⟩,(R u91 Z1354 91),(R u100 Z2038 100),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z726 71),Z4025,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1482,(R Z2299 u173 173),(R u121 Z2942 121)⟩,⟨⟨Z951,Z4126,Z951,Z951⟩,Z1593,(R (R Z2459 u64 64) u176 176),(R (R Z3233 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z3301 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z998,Z4150,Z998,Z998⟩,Z1638,(R u121 Z2532 121)⟩,⟨⟨(R u1 Z377 1),Z3854,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u120 Z1202 120),Z1886,Z2688⟩,⟨⟨Z579,Z3973,Z579,Z579⟩,Z1395,(R Z2138 u170 170),Z2843⟩,⟨⟨(R u65 Z824 65),Z4050,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1513,Z2334,Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3372,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1045,Z1698,Z2583⟩,⟨⟨Z437,Z3912,Z437,Z437⟩,(R u121 (R u91 Z1257 91) 121),(R u70 Z1941 70),Z2745⟩,⟨⟨(R Z627 u69 69),(R Z3993 u106 106),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1416,Z2203,(R u120 Z2898 120)⟩,⟨⟨Z873,Z4083,Z873,Z873⟩,Z1533,Z2383,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3427,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1095 70),(R u100 Z1775 100),Z2624⟩,⟨⟨(R u91 Z503 91),Z3930,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1307,(R u71 Z1991 71),(R u120 Z2781 120)⟩,⟨⟨Z686,Z4011,Z686,Z686⟩,Z1460,Z2235,(R u57 Z2918 57)⟩,⟨⟨Z905,(R Z4113 u106 106),Z905,Z905⟩,Z1570,Z2424,Z3198⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3641,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1144 71),(R u100 Z1836 100),Z2662⟩,⟨⟨(R Z550 u140 140),Z3953,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u91 Z1365 91),(R u57 Z2067 57),Z2806⟩,⟨⟨(R u71 Z732 71),Z4030,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1488,Z2306,(R u57 Z2947 57)⟩,⟨⟨(R Z972 u148 148),Z4131,(R Z972 u148 148),(R Z972 u148 148)⟩,(R (R Z1610 u64 64) u160 160),(R u57 Z2490 57),(R Z3237 u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3313 u112 112),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1002,Z4155,Z1002,Z1002⟩,(R u1 Z1655 1),Z2557⟩,⟨⟨(R u65 Z402 65),Z3897,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1216,Z1895,(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R Z601 u5 5),Z3977,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 Z1404 91),(R Z2142 u170 170),Z2847⟩,⟨⟨(R u65 Z832 65),(R Z4055 u112 112),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1518,Z2342,(R Z3076 u188 188)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3378,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1054 u69 69),(R u100 Z1720 100),(R Z2591 u122 122)⟩,⟨⟨Z448,(R Z3918 u106 106),Z448,Z448⟩,Z1269,(R u70 Z1949 70),(R Z2751 u125 125)⟩,⟨⟨(R u6 Z641 6),Z3997,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1420,(R Z2217 u123 123),(R u120 Z2902 120)⟩,⟨⟨Z880,Z4088,Z880,Z880⟩,Z1544,Z2390,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3472,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1102 70),Z1783,Z2633⟩,⟨⟨(R u91 Z510 91),Z3936,(R u91 Z510 91),(R u91 Z510 91)⟩,(R Z1318 u122 122),(R u71 Z1999 71),Z2785⟩,⟨⟨(R u7 Z701 7),Z4015,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1468,(R u100 Z2257 100),(R u57 Z2922 57)⟩,⟨⟨(R u91 Z929 91),(R Z4117 u106 106),(R u91 Z929 91),(R u91 Z929 91)⟩,Z1575,(R Z2430 u112 112),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3670,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1152 71),(R u100 Z1847 100),(R u100 Z2676 100)⟩,⟨⟨Z554,Z3959,Z554,Z554⟩,(R (R u91 Z1373 91) u123 123),(R u57 Z2076 57),Z2821⟩,⟨⟨Z749,Z4035,Z749,Z749⟩,Z1493,Z2313,(R u57 Z2951 57)⟩,⟨⟨(R Z977 u148 148),Z4135,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1616,(R u57 Z2499 57),Z3257⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458313 ok2458313)
