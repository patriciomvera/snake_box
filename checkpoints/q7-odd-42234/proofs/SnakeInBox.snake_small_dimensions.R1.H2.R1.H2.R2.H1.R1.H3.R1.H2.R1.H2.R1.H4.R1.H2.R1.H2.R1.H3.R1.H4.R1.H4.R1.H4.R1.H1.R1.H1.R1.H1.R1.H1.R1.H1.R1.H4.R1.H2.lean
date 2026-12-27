import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2453387 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 589831) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034107016) (lf 47833655337027) (lf 61030076604459)) (node (node (lf 1319057) (lf 100066832859176) (lf 1319057) (lf 1319057)) (lf 1466515) (lf 8781650092566125297862) (lf 9372022478413690945710)) (node (node (lf 1269787) (lf 125358956118106) (lf 1269787) (lf 1269787)) (lf 16711688377) (lf 120960977551514) (lf 136904768684216)) (node (lf 12013887651) (lf 106115691405495) (lf 4280131071041755430980) (lf 3244301))) (node (node (node (lf 1351813) (lf 16912449543) (lf 1351813) (lf 1351813)) (lf 3288703013) (lf 57729796874309) (lf 68726792478821)) (node (node (lf 10268876947) (lf 117659958689846) (lf 10268876947) (lf 10268876947)) (lf 103366442500260) (lf 14765719748) (lf 1153052362329948336)) (node (node (lf 981886983818403986) (lf 139653278580836) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015911276715) (lf 1135028616763637916) (lf 563017031415988284)) (node (lf 8412490009117514285188) (lf 7084410014100092207262) (lf 1062977070778040516) (lf 3342663))) (node (node (node (lf 630801) (lf 14362001425) (lf 630801) (lf 630801)) (lf 7449600047) (lf 129207314800843) (lf 139104127639725)) (node (node (lf 84023517546408279781031942) (lf 128655343566906) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 105015642841255) (lf 122060287959238) (lf 679987)) (node (lf 4228128799) (lf 68723839311901) (lf 140202699612367) (lf 572024230268092478)) (node (lf 127005338427555) (lf 141300197744829) (lf 127008828350631) (lf 12482723845))) (node (node (node (lf 1302673) (lf 17046683665) (lf 1302673) (lf 1302673)) (lf 11879702697) (lf 14832738501) (lf 69826438291503)) (node (node (lf 31338296188951) (lf 786504) (lf 31338296188951) (lf 31338296188951)) (lf 66524816023593) (lf 16711885015) (lf 7986667575)) (node (lf 53330676293661) (lf 16980091053) (lf 1859683) (lf 141304358969537)) (node (lf 101716168335525) (lf 13356277955) (lf 57731139051561) (lf 16644087928)))) (node (node (node (node (lf 1204359) (lf 14630469639) (lf 1204359) (lf 1204359)) (lf 102815948431523) (lf 56630687899719) (lf 130307900334251)) (node (node (lf 1543675923) (lf 117659019165736) (lf 1543675923) (lf 1543675923)) (lf 12550824099) (lf 12396576851988690042896) (lf 16040927441)) (node (node (lf 102815008792731) (lf 138553095848026) (lf 102815008792731) (lf 102815008792731)) (lf 106115288604825) (lf 53332555816989) (lf 8389615707)) (node (lf 55528088969251) (lf 106115691372719) (lf 4280131069392286416932) (lf 3211535))) (node (node (node (lf 319495) (lf 10200743953) (lf 319495) (lf 319495)) (lf 11879686315) (lf 3837319128084159954952) (lf 68726792478765)) (node (node (lf 10537345173) (lf 126456051843126) (lf 10537345173) (lf 10537345173)) (lf 103366442385556) (lf 120960776175764) (lf 1007733)) (node (node (lf 10805813403) (lf 139653412798566) (lf 10805813403) (lf 10805813403)) (lf 855787295844221098) (lf 69825498701915) (lf 141304224653533)) (node (lf 30239724216359) (lf 9371810785588483047582) (lf 1062977070777794724) (lf 3252619))) (node (node (node (lf 1679505) (lf 786449) (lf 1679505) (lf 1679505)) (lf 16040468655) (lf 1053962173398221003) (lf 16980484301)) (node (node (lf 118208171548823) (lf 12885491776) (lf 118208171548823) (lf 118208171548823)) (lf 855785096552530070) (lf 122060220711062) (lf 8389599349)) (node (lf 10805829783) (lf 106115557187741) (lf 1144036915530088654) (lf 141304358887615)) (node (lf 8486285992611741450374) (lf 141300197744817) (lf 1044962122311188646) (lf 14362001413))) (node (node (node (lf 1433735) (lf 102264782405656) (lf 1433735) (lf 1433735)) (lf 12953460909) (lf 1695823) (lf 16040943791)) (node (node (lf 3246879172297385738248) (lf 16643981384) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 12953526455) (lf 136354006220952) (lf 545000433883349048)) (node (lf 106113677893785) (lf 35738356244535) (lf 15504023779) (lf 17249050817)) (node (lf 128104984289447) (lf 15235342531) (lf 128108608659625) (lf 1187847)))) (node (node (node (node (lf 1597587) (lf 15301640199) (lf 1597587) (lf 1597587)) (lf 129204361715875) (lf 127008023044291) (lf 131407411765419)) (node (node (lf 10403111059) (lf 126455112319016) (lf 10403111059) (lf 10403111059)) (lf 12416606357) (lf 5839151171) (lf 17248919761)) (node (node (lf 120409073885339) (lf 15704342624) (lf 120409073885339) (lf 120409073885339)) (lf 9150449853405433495704) (lf 68725987057693) (lf 8523833403)) (node (lf 125905424130211) (lf 140200686117023) (lf 128108474425509) (lf 3227925))) (node (node (node (lf 1368199) (lf 12214255633) (lf 1368199) (lf 1368199)) (lf 11879686309) (lf 58829979607107) (lf 15906726117)) (node (node (lf 30238247673875) (lf 139650191573046) (lf 30238247673875) (lf 30238247673875)) (lf 4353710855362368126998) (lf 4353854988144777773078) (lf 1007735)) (node (node (lf 10805813397) (lf 138555109113976) (lf 10805813397) (lf 10805813397)) (lf 855786745484361882) (lf 69825498701903) (lf 140754468831420)) (node (lf 56628540203047) (lf 2398355985748246003744) (lf 4353900032388126785574) (lf 1106053))) (node (node (node (lf 1417373) (lf 15435874321) (lf 1417373) (lf 1417373)) (lf 12819226791) (lf 7315628109) (lf 9298226494919463764140)) (node (node (lf 118209782145171) (lf 125357211287616) (lf 118209782145171) (lf 118209782145171)) (lf 1515577) (lf 53332287348761) (lf 8121147495)) (node (lf 12819095707) (lf 16980091067) (lf 1144036915261587614) (lf 140754603065534)) (node (lf 26940786663461) (lf 141300197695665) (lf 66527500755045) (lf 1089632))) (node (node (node (lf 1695919) (lf 119856968712216) (lf 1695919) (lf 1695919)) (lf 3959873587) (lf 14966989007) (lf 17114718415)) (node (node (lf 88520954912905) (lf 14362083414) (lf 88520954912905) (lf 88520954912905)) (lf 106115288719529) (lf 4501428942933745811482) (lf 544999333566283832)) (node (lf 1335331) (lf 69823350956087) (lf 15772475619) (lf 3187075)) (node (lf 128105521160357) (lf 55530236715075) (lf 16712016101) (lf 11274616839)))) (node (node (node (node (lf 172037) (lf 15704342535) (lf 172037) (lf 172037)) (lf 1053937981860438178) (lf 1035945575395639430) (lf 1071986469458493610)) (node (node (lf 1220629) (lf 139649252048936) (lf 1220629) (lf 1220629)) (lf 12685090981) (lf 14832836805) (lf 17248690353)) (node (node (lf 120409073868947) (lf 126459138850916) (lf 120409073868947) (lf 120409073868947)) (lf 4501284809600976371738) (lf 139103053766861) (lf 2072701)) (node (lf 11611218085) (lf 140200551866543) (lf 130307766132933) (lf 3178801))) (node (node (node (lf 684626317392527492) (lf 12885426193) (lf 684626317392527492) (lf 684626317392527492)) (lf 15906218149) (lf 129206375243971) (lf 139104127639781)) (node (node (lf 47832447000599) (lf 119859250413626) (lf 47832447000599) (lf 47832447000599)) (lf 105015777091763) (lf 122610110881991) (lf 1007699)) (node (lf 14832345237) (lf 68723839311931) (lf 69825364418591) (lf 2089087)) (node (lf 100617059377319) (lf 292766964886405152) (lf 128108608643271) (lf 10201636888))) (node (node (node (lf 253969) (lf 16643981329) (lf 253969) (lf 253969)) (lf 1450033) (lf 15906480331) (lf 61030076833839)) (node (node (lf 7896026202252887867526) (lf 138551351017536) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 31339772715033) (lf 66526963769417) (lf 8523800663)) (node (lf 14966841503) (lf 12953559197) (lf 436900847076180000) (lf 141304359002361)) (node (lf 3837174991453258285064) (lf 9445602264933595480224) (lf 66527500754985) (lf 15436128358))) (node (node (node (lf 270353) (lf 128653061865496) (lf 270353) (lf 270353)) (lf 3959840787) (lf 16040714443) (lf 140203773485263)) (node (node (lf 7969822190145161576596) (lf 136353804124246) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297257) (lf 122610245001371) (lf 136904835801273)) (node (lf 15235063971) (lf 69823216705591) (lf 15772442787) (lf 3326211)) (node (lf 8560118009301034123428) (lf 15369543875) (lf 1117020816129425576) (lf 12482723847))))) (node (node (node (node (node (lf 1204357) (lf 1105992) (lf 1204357) (lf 1204357)) (lf 1400875) (lf 56629748359235) (lf 131407546245323)) (node (node (lf 1450129) (lf 102265856147496) (lf 1450129) (lf 1450129)) (lf 12550856883) (lf 1712209) (lf 16040960233)) (node (node (lf 50031738724379) (lf 126458467762266) (lf 50031738724379) (lf 50031738724379)) (lf 12416524441) (lf 122060489179290) (lf 1153058409375531192)) (node (lf 15235113123) (lf 106115691405487) (lf 4280131071041755430948) (lf 3260685))) (node (node (node (lf 1613957) (lf 16912539772) (lf 1613957) (lf 1613957)) (lf 4094042157) (lf 3246987285079943315464) (lf 59930565189709)) (node (node (lf 10537312403) (lf 119858981978166) (lf 10537312403) (lf 10537312403)) (lf 103366442500244) (lf 14765719700) (lf 1153052362061512880)) (node (node (lf 981886983952621714) (lf 128658296356966) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911276699) (lf 1826911) (lf 563017030879117372)) (node (lf 1368103) (lf 9371810785588751548590) (lf 1062977070778040484) (lf 3342673))) (node (node (node (lf 9887797121271134814212) (lf 14362484822) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879702699) (lf 129207314768067) (lf 16980484325)) (node (node (lf 100615582834835) (lf 136351925076026) (lf 100615582834835) (lf 100615582834835)) (lf 105015642841239) (lf 122060287959190) (lf 4501537042519412064306)) (node (lf 6375612447) (lf 11658900734477227884572) (lf 140202699612319) (lf 572022031244836926)) (node (lf 127005875298467) (lf 106115691389105) (lf 131407143297191) (lf 12483338298))) (node (node (node (lf 1433745) (lf 17046839422) (lf 1433745) (lf 1433745)) (lf 12953460911) (lf 15906480325) (lf 16040943847)) (node (node (lf 48932092846103) (lf 15301640264) (lf 48932092846103) (lf 48932092846103)) (lf 66524816023577) (lf 14564384921) (lf 2039929)) (node (lf 53330676293657) (lf 16980091037) (lf 6913040483) (lf 17249067201)) (node (lf 92919941079177) (lf 13624713411) (lf 66527500509225) (lf 16912523388)))) (node (node (node (node (lf 1335431) (lf 14630838362) (lf 1335431) (lf 1335431)) (lf 129204227498147) (lf 98531217821735768159698950) (lf 130307900137643)) (node (node (lf 5570224147) (lf 119858042454056) (lf 5570224147) (lf 5570224147)) (lf 12550824083) (lf 14027448525) (lf 16040927409)) (node (node (lf 120407194837147) (lf 139652607492186) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184553) (lf 68725718605901) (lf 8389615675)) (node (lf 55528357437477) (lf 106115691372703) (lf 4280131071041755185188) (lf 3244303))) (node (node (node (lf 581639) (lf 10201735192) (lf 581639) (lf 581639)) (lf 11611234469) (lf 1663051) (lf 68726792429645)) (node (node (lf 1253525) (lf 128655075131446) (lf 1253525) (lf 1253525)) (lf 1499191) (lf 1761367) (lf 958563)) (node (node (lf 10537361557) (lf 136355146301546) (lf 10537361557) (lf 10537361557)) (lf 855787295844221082) (lf 53332690034719) (lf 141304224522429)) (node (lf 56628003282983) (lf 9371806279240076607646) (lf 1892455) (lf 3187075))) (node (node (node (lf 1286277) (lf 1187936) (lf 1286277) (lf 1286277)) (lf 11745452199) (lf 1053962173398212802) (lf 16980484269)) (node (node (lf 118209782161559) (lf 117660629778496) (lf 118209782161559) (lf 118209782161559)) (lf 828762948696850582) (lf 1777753) (lf 8121131109)) (node (lf 12819112095) (lf 139101174472891) (lf 1004422578034032798) (lf 141304358756543)) (node (lf 8486322021408760414342) (lf 106115557171377) (lf 1071984270166769830) (lf 14362386518))) (node (node (node (lf 1695879) (lf 105563317338136) (lf 1695879) (lf 1695879)) (lf 12953460905) (lf 7449862223) (lf 17114718439)) (node (node (lf 3246879176145877778440) (lf 16912449608) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 12416639145) (lf 1794139) (lf 545000433883217976)) (node (lf 725166411895472272) (lf 35738356244527) (lf 15772459235) (lf 17249018049)) (node (lf 128105521160359) (lf 15235375299) (lf 16712016103) (lf 1187975)))) (node (node (node (node (lf 1597603) (lf 15301927012) (lf 1597603) (lf 1597603)) (lf 129205167055019) (lf 127008023109831) (lf 129207851638955)) (node (node (lf 12013723795) (lf 128654135607336) (lf 12013723795) (lf 12013723795)) (lf 12685041829) (lf 5839151123) (lf 17248919729)) (node (node (lf 102815008776339) (lf 16643981408) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 14832853197) (lf 8255266907)) (node (lf 11611185315) (lf 105015911309487) (lf 130307497681093) (lf 3162391))) (node (node (node (lf 1630343) (lf 12215001142) (lf 1630343) (lf 1630343)) (lf 12685025453) (lf 120410416455883) (lf 16980484331)) (node (node (lf 47830433718291) (lf 105565599039546) (lf 47830433718291) (lf 47830433718291)) (lf 4353683833214512447510) (lf 4353827965996922093590) (lf 974947)) (node (node (lf 12684894365) (lf 139654620758136) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 69825498701855) (lf 140754468700348)) (node (lf 96218610196643) (lf 292768064666533936) (lf 4353927054535982366758) (lf 1187845))) (node (node (node (lf 1679517) (lf 15436226662) (lf 1679517) (lf 1679517)) (lf 16040452263) (lf 14027432139) (lf 1957999)) (node (node (lf 118209782210711) (lf 126456722931776) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558569) (lf 66526426882121) (lf 8121147479)) (node (lf 14966579355) (lf 139100906021037) (lf 53332690051153) (lf 140754602934462)) (node (lf 57727649128487) (lf 7121298999747529801888) (lf 57731273498697) (lf 15301640197))) (node (node (node (lf 927837191354318982) (lf 10201333784) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691405347) (lf 16040730831) (lf 17114718383)) (node (node (lf 119307817394325) (lf 125358687682646) (lf 119307817394325) (lf 119307817394325)) (lf 106115288719513) (lf 4501428942383386017818) (lf 141303956185305)) (node (lf 11208532131) (lf 69823350956079) (lf 15504007363) (lf 3195139)) (node (lf 128104447385737) (lf 55530505150531) (lf 15638241449) (lf 11275395112)))) (node (node (node (node (lf 303109) (lf 15704580202) (lf 303109) (lf 303109)) (lf 1053944578930204834) (lf 1035945575865442438) (lf 1062978719843958954)) (node (node (lf 1243008891726479364) (lf 102266795671606) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 12685090965) (lf 14832836757) (lf 1153052362330144976)) (node (node (lf 837756402579759250) (lf 128658162139236) (lf 837756402579759250) (lf 837756402579759250)) (lf 105016045559979) (lf 139103053766813) (lf 68727329366077)) (node (lf 125905692598437) (lf 140200551866527) (lf 130307766132901) (lf 3178809))) (node (node (node (lf 756683911430455428) (lf 12886089792) (lf 756683911430455428) (lf 756683911430455428)) (lf 15906349229) (lf 129207314784459) (lf 130307900350669)) (node (node (lf 47832446984211) (lf 12483035194) (lf 47832446984211) (lf 47832446984211)) (lf 105015777091751) (lf 122610110881943) (lf 1007667)) (node (lf 14832607389) (lf 68723570860077) (lf 122610245099727) (lf 572024230805094494)) (node (lf 127005338443943) (lf 106115691421881) (lf 128108608643239) (lf 11275378728))) (node (node (node (lf 385041) (lf 16644186232) (lf 385041) (lf 385041)) (lf 35737416605737) (lf 14027432133) (lf 69826438324303)) (node (node (lf 7896026205551489900678) (lf 139650862661696) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 66524279136297) (lf 53332287234073) (lf 8523800631)) (node (lf 8191210140627843104918) (lf 16980123837) (lf 436900847076114464) (lf 17249067261)) (node (lf 3837174995301750325256) (lf 9445602264933327044768) (lf 57731273269289) (lf 15704342533))) (node (node (node (lf 401425) (lf 136349643374616) (lf 401425) (lf 401425)) (lf 1499315) (lf 14966972615) (lf 140203773485231)) (node (node (lf 7969822186296669536392) (lf 138552827412566) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614297241) (lf 122060556427466) (lf 140754200363224)) (node (lf 11476983971) (lf 69823216705583) (lf 8634112179769926238370) (lf 3350935)) (node (lf 8560081976655523119240) (lf 15369609413) (lf 1925227) (lf 12483354682))))) (node (node (node (node (node (lf 1335429) (lf 14362001415) (lf 1335429) (lf 1335429)) (lf 102816082665643) (lf 47834058006599) (lf 131407546245291)) (node (node (lf 1712273) (lf 105564391079976) (lf 1712273) (lf 1712273)) (lf 12282388643) (lf 53331750412361) (lf 17248936173)) (node (node (lf 50031738740763) (lf 128657491050586) (lf 50031738740763) (lf 50031738740763)) (lf 16711622825) (lf 1810525) (lf 8523849851)) (node (lf 8338730055520019054755) (lf 106115691405471) (lf 3984965149814424109092) (lf 3326221))) (node (node (node (lf 73735) (lf 17046683655) (lf 73735) (lf 73735)) (lf 7315267629) (lf 3837319124235667931144) (lf 59930565189677)) (node (node (lf 1220755) (lf 12214599734) (lf 1220755) (lf 1220755)) (lf 101167016476820) (lf 14497120404) (lf 1153051262549885104)) (node (node (lf 1286173) (lf 136354877866086) (lf 1286173) (lf 1286173)) (lf 105015911211163) (lf 53332690034775) (lf 4612235521360850026556)) (node (lf 30239321546787) (lf 9371810785588751548574) (lf 1044961022799544484) (lf 3342701))) (node (node (node (lf 1286289) (lf 14630469649) (lf 1286289) (lf 1286289)) (lf 11879702695) (lf 981897982156300482) (lf 15906676941)) (node (node (lf 118207768879251) (lf 138550948364346) (lf 118207768879251) (lf 118207768879251)) (lf 105015642742935) (lf 118761685827734) (lf 1859763)) (node (lf 3468267126628559306774) (lf 12953559227) (lf 140202699579599) (lf 4686022498755334094910)) (node (lf 127005875364007) (lf 141300197744825) (lf 1071984270166999238) (lf 12885991488))) (node (node (node (lf 1695889) (lf 92369177608216) (lf 1695889) (lf 1695889)) (lf 106114751766697) (lf 15906611405) (lf 17114718443)) (node (node (lf 3246771085906328846344) (lf 15435874376) (lf 3246771085906328846344) (lf 3246771085906328846344)) (lf 66524279021593) (lf 136903762043033) (lf 66528306077753)) (node (lf 106113677910173) (lf 9298023808194401632412) (lf 7181475939) (lf 17249050873)) (node (lf 128104447402149) (lf 15235326147) (lf 15638257893) (lf 17046683653)))) (node (node (node (node (lf 1597575) (lf 786439) (lf 1597575) (lf 1597575)) (lf 129205167038635) (lf 118211393151171) (lf 131407411962059)) (node (node (lf 10134659219) (lf 11275075624) (lf 10134659219) (lf 10134659219)) (lf 12685090995) (lf 114912791199888) (lf 17248936113)) (node (node (lf 102814874558611) (lf 15301640288) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184537) (lf 68725718605853) (lf 8523833451)) (node (lf 95119098552483) (lf 140200686117047) (lf 130307766132963) (lf 3260687))) (node (node (node (lf 1122439) (lf 11274616849) (lf 1122439) (lf 1122439)) (lf 12684992683) (lf 58829979623499) (lf 68726792429613)) (node (node (lf 1286293) (lf 136351656640566) (lf 1286293) (lf 1286293)) (lf 2287648496959042666518) (lf 4353854988144777773126) (lf 958547)) (node (node (lf 12684861595) (lf 138554169589866) (lf 12684861595) (lf 12684861595)) (lf 855787295844155546) (lf 69825498701911) (lf 139104127525053)) (node (lf 56628540153895) (lf 1581121) (lf 4353927054535982596166) (lf 3219847))) (node (node (node (lf 1417349) (lf 15301640209) (lf 1417349) (lf 1417349)) (lf 12819226795) (lf 1679437) (lf 139104127590605)) (node (node (lf 100615985488019) (lf 119859653066816) (lf 100615985488019) (lf 100615985488019)) (lf 855785096552431766) (lf 53332287348809) (lf 8389566565)) (node (lf 14966595743) (lf 12685107373) (lf 1144036915530088606) (lf 140203773386943)) (node (lf 8486322024707295297670) (lf 141300197728441) (lf 1071983720075411622) (lf 14630469637))) (node (node (node (lf 1433759) (lf 10201137176) (lf 1433759) (lf 1433759)) (lf 7084346957107568115856) (lf 14027448523) (lf 16040911055)) (node (node (lf 3246879176145877762056) (lf 17046683720) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 12416639129) (lf 4501428942933745877066) (lf 4464643554372395663416)) (node (lf 864779649745649808) (lf 69823350956091) (lf 15369789635) (lf 1157564759124410560)) (node (lf 128104447402121) (lf 1017924579749298371) (lf 15638257833) (lf 10200743943)))) (node (node (node (node (lf 873787397950718084) (lf 15435874311) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167022243) (lf 963883583311200390) (lf 1071986469458690250)) (node (node (lf 12013756563) (lf 136350717116456) (lf 12013756563) (lf 12013756563)) (lf 12685041813) (lf 6107586627) (lf 17248886993)) (node (node (lf 120407194820755) (lf 16912449632) (lf 120407194820755) (lf 120407194820755)) (lf 4501284810151336230954) (lf 16980353243) (lf 8255266875)) (node (lf 125905692565667) (lf 105015911309471) (lf 130307497681061) (lf 3227927))) (node (node (node (lf 1122313) (lf 12482723857) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 129206509478091) (lf 15906726093)) (node (node (lf 30238650343447) (lf 12482838586) (lf 30238650343447) (lf 30238650343447)) (lf 4353710855362368028694) (lf 4353854988144777674774) (lf 974931)) (node (node (lf 14832378013) (lf 139654889193596) (lf 14832378013) (lf 14832378013)) (lf 35738222026797) (lf 69825364451415) (lf 139104060407996)) (node (lf 100616656707747) (lf 292768064666533920) (lf 4353927053985891008550) (lf 1089553))) (node (node (node (lf 1679533) (lf 15704342545) (lf 1679533) (lf 1679533)) (lf 16040583343) (lf 13758980293) (lf 69826438324327)) (node (node (lf 6715326495144419672198) (lf 128655746220096) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953558553) (lf 48934106505241) (lf 8121147447)) (node (lf 12819095703) (lf 139100906021021) (lf 53332690051105) (lf 1153061708313116862)) (node (lf 57728185999399) (lf 9445602264933595545776) (lf 57731273498665) (lf 15301910628))) (node (node (node (lf 1187857) (lf 125354526933016) (lf 1187857) (lf 1187857)) (lf 3691405331) (lf 13893198023) (lf 140203773485287)) (node (node (lf 6789122479188201341064) (lf 126458199326806) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184567) (lf 122610379350219) (lf 141303956185273)) (node (lf 11476967587) (lf 69823350956063) (lf 15504007331) (lf 3219847)) (node (lf 128105521225897) (lf 55530505183301) (lf 136904835899561) (lf 12214255623)))) (node (node (node (node (lf 1122437) (lf 16643981319) (lf 1122437) (lf 1122437)) (lf 1053944579064422562) (lf 44535120453701) (lf 1071985919098699946)) (node (node (lf 86321931657363) (lf 105565330604086) (lf 86321931657363) (lf 86321931657363)) (lf 12416491669) (lf 14564237461) (lf 1153052362330144944)) (node (node (lf 981871590655615122) (lf 136354743648356) (lf 981871590655615122) (lf 981871590655615122)) (lf 105016045559963) (lf 16980353229) (lf 563017031416119388)) (node (lf 15369314469) (lf 140200551833775) (lf 128108474179749) (lf 3277117))) (node (node (node (lf 237585) (lf 589841) (lf 237585) (lf 237585)) (lf 8707709976289488486564) (lf 120410416439491) (lf 130307900350637)) (node (node (lf 47832447049751) (lf 125356808634426) (lf 47832447049751) (lf 47832447049751)) (lf 105015777091735) (lf 119311441649815) (lf 811091)) (node (lf 8117414157133615939732) (lf 68723570860061) (lf 140202699612375) (lf 572024230805094462)) (node (lf 127005875314855) (lf 106115691421873) (lf 128108608413863) (lf 12214255621))) (node (node (node (lf 647185) (lf 16912449553) (lf 647185) (lf 647185)) (lf 11215908654132681342992) (lf 14832771277) (lf 69826438324271)) (node (node (lf 7896026205551422750854) (lf 14362001480) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524279136281) (lf 66526963769369) (lf 7986798679)) (node (lf 53330676293663) (lf 139101174472877) (lf 436900846807679008) (lf 141304359002305)) (node (lf 3837174995301750308872) (lf 9445602263833815416992) (lf 66527500738633) (lf 15704563818))) (node (node (node (lf 663569) (lf 138548666662936) (lf 663569) (lf 663569)) (lf 1532083) (lf 16040714439) (lf 140203773452495)) (node (node (lf 7969822190145161576584) (lf 139652339056726) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12953526441) (lf 122060556427418) (lf 140754200363192)) (node (lf 12013854883) (lf 69823216705567) (lf 1876069) (lf 3178765)) (node (lf 8560118005452542083208) (lf 1026932878448541828) (lf 61030211084363) (lf 12885426183))))) (node (node (node (node (node (lf 1597573) (lf 14362402902) (lf 1597573) (lf 1597573)) (lf 129204361732267) (lf 56630151028807) (lf 130307900334283)) (node (node (lf 1204243) (lf 11274879016) (lf 1204243) (lf 1204243)) (lf 12282388627) (lf 53331750395977) (lf 17248936169)) (node (node (lf 87421711769747) (lf 136354072559706) (lf 87421711769747) (lf 87421711769747)) (lf 16711622809) (lf 68725987057755) (lf 8389615723)) (node (lf 1351717) (lf 140200686117051) (lf 4280113054993776934948) (lf 3162383))) (node (node (node (lf 188423) (lf 17046757502) (lf 188423) (lf 188423)) (lf 7315365933) (lf 3837319128084159971336) (lf 68726792478797)) (node (node (lf 10537345173) (lf 125356540198966) (lf 10537345173) (lf 10537345173)) (lf 103366039732372) (lf 14765555860) (lf 974965)) (node (node (lf 4093911069) (lf 138553901154406) (lf 4093911069) (lf 4093911069)) (lf 102816351084699) (lf 53332690034767) (lf 563013732344234044)) (node (lf 56627600613411) (lf 9371810785588751483038) (lf 1062975421309026468) (lf 3285391))) (node (node (node (lf 1417361) (lf 14630920282) (lf 1417361) (lf 1417361)) (lf 12819243183) (lf 1053955576194228418) (lf 15906676909)) (node (node (lf 100615985504407) (lf 139650460008506) (lf 100615985504407) (lf 100615985504407)) (lf 855785096552530086) (lf 999917878962077846) (lf 1851570)) (node (lf 10805829787) (lf 106115557187757) (lf 140202699579551) (lf 141304358887647)) (node (lf 6715398561535624495238) (lf 106115691323553) (lf 1071984270166999206) (lf 1089608))) (node (node (node (lf 1302663) (lf 100065759117336) (lf 1302663) (lf 1302663)) (lf 11879686313) (lf 8707854109071898132676) (lf 16040943823)) (node (node (lf 3246879176145877778452) (lf 15704342600) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 11511308765289750265880) (lf 16711884953) (lf 545000433883349080)) (node (lf 106113677910169) (lf 1564735) (lf 7181492323) (lf 141304224751809)) (node (lf 101716705222823) (lf 13624729795) (lf 136904835916005) (lf 17046741118)))) (node (node (node (node (lf 1335443) (lf 1106016) (lf 1335443) (lf 1335443)) (lf 102816082649251) (lf 127007486173379) (lf 131407411962027)) (node (node (lf 10403094675) (lf 125355600674856) (lf 10403094675) (lf 10403094675)) (lf 12416606373) (lf 6107619411) (lf 17248919785)) (node (node (lf 120407060603027) (lf 15435874400) (lf 120407060603027) (lf 120407060603027)) (lf 136901614182553) (lf 68725987057741) (lf 8523833435)) (node (lf 11342749859) (lf 140200686117039) (lf 128108474425541) (lf 3326223))) (node (node (node (lf 1237127) (lf 11275477032) (lf 1237127) (lf 1237127)) (lf 15906218155) (lf 58829979639883) (lf 13429788191944442740780)) (node (node (lf 1237015) (lf 138550679928886) (lf 1237015) (lf 1237015)) (lf 4353710855362368127014) (lf 3468384250458863616022) (lf 958515)) (node (node (lf 14832345243) (lf 139653681234026) (lf 14832345243) (lf 14832345243)) (lf 846779546229620890) (lf 53332690001951) (lf 140754468831452)) (node (lf 56628540137507) (lf 35738356228129) (lf 4353927054535982596134) (lf 1089543))) (node (node (node (lf 1679493) (lf 15302008932) (lf 1679493) (lf 1679493)) (lf 16040452267) (lf 7315529805) (lf 139104127590573)) (node (node (lf 118208171532435) (lf 12885688384) (lf 118208171532435) (lf 118208171532435)) (lf 855784546461073558) (lf 66526963769431) (lf 8523817079)) (node (lf 10671579287) (lf 12685107357) (lf 1144036915530023070) (lf 140754603065566)) (node (lf 1384489) (lf 141300197728433) (lf 1908841) (lf 14630821978))) (node (node (node (lf 1695903) (lf 117657945423896) (lf 1695903) (lf 1695903)) (lf 1466419) (lf 14027448519) (lf 16040911023)) (node (node (lf 101715094462613) (lf 119861129461846) (lf 101715094462613) (lf 101715094462613)) (lf 16711622839) (lf 4501428942933745877018) (lf 545000433077911608)) (node (lf 864779649611399312) (lf 35738356211743) (lf 15369789603) (lf 3162371)) (node (lf 101716705222821) (lf 1613893) (lf 136904835915945) (lf 10201653272)))) (node (node (node (node (lf 1089541) (lf 15436144742) (lf 1089541) (lf 1089541)) (lf 837765199746654370) (lf 1035941177349128326) (lf 1071986469458690218)) (node (node (lf 801725406134829203) (lf 138549740404776) (lf 801725406134829203) (lf 801725406134829203)) (lf 12013838485) (lf 6107586579) (lf 17248886961)) (node (node (lf 120409073901723) (lf 17046683744) (lf 120409073901723) (lf 120409073901723)) (lf 4501284810151336230938) (lf 14832853149) (lf 8255135803)) (node (lf 15369281699) (lf 140200551866551) (lf 125909316706469) (lf 3277079))) (node (node (node (lf 40134926082057) (lf 12483436602) (lf 40134926082057) (lf 40134926082057)) (lf 12684992677) (lf 120410282221763) (lf 15906726061)) (node (node (lf 47830836387863) (lf 117660227125306) (lf 47830836387863) (lf 47830836387863)) (lf 4353710854812276670486) (lf 4353854987594686316566) (lf 974899)) (node (lf 12684861589) (lf 35738222026781) (lf 69825364451359) (lf 1153060608667254972)) (node (lf 127004935774371) (lf 292768064398032928) (lf 131407277777123) (lf 1187973))) (node (node (node (lf 918828892453732484) (lf 15704662122) (lf 918828892453732484) (lf 918828892453732484)) (lf 8781505959783715651750) (lf 14832738507) (lf 61030076833871)) (node (node (lf 7895918115861830975622) (lf 136352327729216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524816023607) (lf 66526426882073) (lf 8523800679)) (node (lf 14966579351) (lf 12953559213) (lf 436900847076180048) (lf 140203706269886)) (node (lf 26940786647049) (lf 9445602264933595545760) (lf 66527500755017) (lf 15435874309))) (node (node (node (lf 139273) (lf 126454038577176) (lf 139273) (lf 139273)) (lf 3959840803) (lf 14966972619) (lf 131407411994799)) (node (node (lf 7969714099905612644488) (lf 128657222615126) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107875993) (lf 122610379350171) (lf 141303956054201)) (node (lf 12013838499) (lf 34638576148527) (lf 15772442819) (lf 3227907)) (node (lf 6789194545579406164104) (lf 13758931139) (lf 16712016041) (lf 12214919222)))) (node (node (node (node (lf 1220741) (lf 16644104312) (lf 1220741) (lf 1220741)) (lf 1417261) (lf 48933166964805) (lf 1941613)) (node (node (lf 10268876947) (lf 12214403126) (lf 10268876947) (lf 10268876947)) (lf 12684927125) (lf 14832672917) (lf 1071986469257216176)) (node (node (lf 981886983952629915) (lf 138553766936676) (lf 981886983952629915) (lf 981886983952629915)) (lf 103916399583387) (lf 16980353181) (lf 563017031416119356)) (node (lf 15369347237) (lf 140200551833759) (lf 130307497435301) (lf 3350935))) (node (node (node (lf 368657) (lf 1187912) (lf 368657) (lf 368657)) (lf 7449468967) (lf 129206509461699) (lf 139104127639757)) (node (node (lf 84022336846697872777953286) (lf 126456320278586) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101717107859607) (lf 122609976533143) (lf 811059)) (node (lf 1302559) (lf 68723839311917) (lf 122610245099679) (lf 572024230804963390)) (node (lf 100617059360931) (lf 106115691421857) (lf 131407143526567) (lf 12214902838))) (node (node (node (lf 9961593105864873607174) (lf 16912621692) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702701) (lf 15906513101) (lf 69826438291535)) (node (node (lf 1253401) (lf 14630469704) (lf 1253401) (lf 1253401)) (lf 35737953443865) (lf 66526426767385) (lf 7986798647)) (node (lf 53328528777241) (lf 139101174472861) (lf 436899747296051232) (lf 17249067257)) (node (lf 97318121824421) (lf 4765294659) (lf 66527500738601) (lf 16643981317))) (node (node (node (lf 1187977) (lf 139648178307096) (lf 1187977) (lf 1187977)) (lf 1466531) (lf 16040845519) (lf 140203773452463)) (node (node (lf 7969822190145161560200) (lf 14630518874) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12953526425) (lf 999920078253801626) (lf 140754200232120)) (node (lf 15235080355) (lf 69823216672799) (lf 59930430971941) (lf 3195149)) (node (lf 8560118009301034123400) (lf 1630279) (lf 61030211084331) (lf 12886007872))))))
set_option maxRecDepth 524288 in
private def p2453387 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x138437f49eb86021bf24f4c38712b9279e29184c293cb09ec17482c893c714fc26449e184d60f724efc4430a05277618589db84d607fa4ecc35d00ad275e13d82eb059527561ff84c493a70c1438049d18a7a13224e7c5070e41273614382850029272e17a86fc93931d7439749c785ea1bfa4e2c5e70df5270e31c873093830ffc25649bf860226f63b586fc937719ac35149b986b60f724dbc27b05de0b2a4dac5630b0526ce1ab80569353115c4d449b189c2130a4d7c5a50b46118c3238056933f11f44cf49ad842a18724d3c6630c39268e367873c933f095403949938ebe1d3a4b1c5750029181630289110e0e24543868917133e258c4c989a7133e1814488870d122e1c1c48a871311fe212c40787d106aa0d4c02b89ad09fe10cc4d18756935b18144888993134e1c3448b831d0ead264e30289110e0e2454386891710961c4c47f89a7101e264c1cc899c934f1814488870d122e203c425871311fe269c3398992935706b42d749a7933e1814488870d122e1c1c48a871311fe212c40789a70e92268c23c84ff063a1cca4d4c4590e5d269e30289110e1a245c3838915134b1d6c3a949a387360e64039499f8c0a244438988ff0e0e145448a49978aea1b1a4bac56f0d8d25563ad81b18ce21d3a0d7c0bd017606bc0d8861192aa0002302c6050c22245a4b8c39b0a8e1d5a302c997122a18144b88213042a0834425880f0fa21c3c4ba88ff0886110421d801500e6015c08c828b0a36266a308c997122a25c430286110426212c407899f073601cc23b89a18eb61d3a4cfc9710c0a265c48a8611133b1d6c3a849978c0a25c41098215041a212c40787d10e0a1c2448b88ff0886110421d801500e6015c4cb811905160e6c09d832a93370cac0ac84fc932f18144b88213042a212c40787d10e0a1c2448b88ff0886264c00a8995823213f24c6c0b9056125ce0d682ae8f1302e4258460592e2084c106884b101e1f443028789122e1c14387891511fe045c08c811100e625ac31f80570c2a146423f84fa8f1318144b88213041a212c40787d112e6245438488ff022e046408889930f1225ac02b84fb1303119430a49738c0a25c4192898c8c0b26544b8898112e6140c47f870f122e1c2448a8605132e1ca43a74997930225cc28188ff0e1e245c384897f122926564b9850311fe1c3c33289168c0b265439a86050ead265619087350c121b1a4b9c971041a084c4b988ff0e1224544c0870f122e26544cb89998c6618524cbc6050e8e1cc24cac6c50c121cc43a5832a93230c8436349739096203c3e885011326245c382891512e6146c02b498192e2084c425880f063e260448b8991122a1c2447f85031327150c2a080729323260448b8971063626324c7c5710d8d26363ad89838cca1d424c0c971063e083442587d10e0a1c3c48a88ff06aa26324b9c5190a0125c642587d112e225cc362832f1302260c48b87050e1e245447f835506a6263628089878a32015a4c1c98112e225cc362832f0662212c40787d107360e643c480730c32262c48a870911fe1504281498192e225cc362832f0662212c40787d112ea245c1cd839900e610d4220898092e725c4425880f0fa225cc48b898d0f1218744c3832f065a0a2414589830029261e407884b12e6245c4c687890c3a185c4b887d11316261c48a870911fe1104039839912ee0cc24c6c973122e25c4425880f0fa20e6c196833105120a2c00a89870c36262c48a870911fe150c281498b86aa18fa4c3c84b0fa2110c21c898191fe1c2448a835506a6015a4b9c9711096203c3e887050e1e245447f8973088625d4197897785120a2c00a49758e0a24541aa897692e7186c31f851b0a0125c6425880f0fa225cc0968971022e04644b5897b0f12245c3828977122a18fc4ba497b8c2e187411d845900ad25c64b9812d10961f4447f897b0e1225c24b9c84b0fa225cc08c810d11fe1c3c3848917122a18fc4bfc75b0e6125ce425880f0fa225ac4c38117022225cc00a8289065225fc30b861d0c7e110448a80730e0a26024c3c987023a04bc47f8709122a26263198734930f23fc38489150e1e245c3e8880f12d6212c084863f12f925ce425880f0fa2045c088896d088618fc30e89150e0a25ca4c2c2510309260e425880f088610fc47f80730e1e26061cc891692ff0544425880f0fa20954039867908f2245c4ba87050e1e245447f81110c7d25ee47f8709122a25d442587d1025a0d4c02b845712f525f6332861692f723fc38489150e1e245c4bcc75b0e5d25de42587d10e0a1c3c48a88ff06a610ec02b49759096203c3e8861b0c3215dc2bc80150232044c47f870f12e7245c3c4c67b0cf201ca3bfc7890eeb010c3ba877e92e318fc48a496f8376095a3b7c76f000125b62bb84430c3525ae2bb8579002925a600080430ede1eac3be49678c96015a4b2c4cb0dcd258e3ad87328c7f190431f805692c311044afc54109f5257613e83450655256e362894692b31b6c1bc873c92af1b742d6495580be1dcc3d6878892a71e2402f495185ae1ba24a7c2710d8525361f283e30c291bc637886a70ddd252e1ff85b09293032c2624947837a17224a2c5c1059d250e1fc84a4928302ac252493f913a24f61708880927724ec47884d911b924ee26784d311c124e644f84d3114124de47984cf1219) (q (ReplayFast.packedGroup 6 0x2c36041807f0b9e177c100882e95df2c841998b0d15de187c24d8afa962715ec3634aef90960ccc5868b2f01322c4c14f835b1076058c41f84cb15de2ce44174b2f90ae1c541a8883696270ccc586876503ae215c2b28b131657173c2c14b13907e075c42b85651626160a594c409164719542d64b138afa021404185d310a62bf43518af10ca62c144314b0d90ae0ec442f4b058a5a1cea1d8c6cd1619075e26581871626216c5918b2b10762cbc594882f076209f415282a101320ccc59e884309ce20ac16f8b35015e02e40eb88328763061c59483b109ce20aa1d8c83b105e20dc5988099167a210c0c384cb05be2cd458280af01720a84419833303af0b241b38b3305be03b40eb83b0967b132c272884b107e20ac59dc163167300dc59bc2df01d92cc60c3808100fe0a94154826f04f60ccc41982d306d20ac415780af03a203d41d88b3310552cbe595883b16462c4c42d82d105de0c1c419882b166220dc1b48271165e0ac259ac4cb01ce2cce0b1884a96632c4c42d8b2b107609f4183882b060a20bc37c86f705a2061c2be84cb0106212c41f8163006e03b404c82a706a22afa597c0b916412cae589885b06022c4c42d8b2b0b9e26f2595cb1310b626f40c38b1310b62ca42be80830102012402386f307ba0f6c1ad86510bd62caa596c27105612cae589885b0de620bc59188570aca0214041806500c6214c35086530d0216bc1c681ad10652ca6041807f0bee0802593c333164b0bbc13d82a096472c4c42d857d15fa2c862708842963b1b2c58bc6d116392c4e2658b1310761b2c0c38b1f162e214c58ec5d10dcd2c5e3658b170dda0b4416b82e1163a20ca58bc6cb010601fc2e785df162e20ba58fc57d0d9e1b444318853163e1bc42e78af0963f1b5441986d110a60b441708b1d905e020c03f81bd03ed2c6632a85ae962b0ba41ee4b13830e2c544218b19105e177c58986cf0daa218c4198a39019620ac58dc2e50de12c66041807f16321b4436a8853106606f417881f696331b2c041807f0dce173c58bc20105a21baa58ac6cb010601fc3698b13105e1b9c2e78ae504012c4e36585df0dcd2c363838b0c96230fd42c043f187e210042124b0584de09ec5828832961f020403f80610fd602ac15280f5050209ec06e4b0d8c421c7a585c1ad0b612c2613f828100292c1e2f587650df92c161b4898c960702140418b018c3e1a9257fcaf110a52bf636c86dd10c6214c2f58af095f71d94397494f8e2a253a57cc351074d1eb605c80ea8ee71eb43b94af782c21dfe3bf805e95eb1414579c5230ab12bc604280830092011c33589bb0ca21a7a577c08300fe1b2c42d85f715db0c141004aeb82c615724ddc08501061d6c4dd477d8efa010a574c565010a020c30f86a50cd6173c2d6885295cf0ccc3904ae585a22812571c38707b12b860ff81bd10652b7e172882e8ee30b8c375476f8ee21dba56ec40909592b6e1c683da95b3159456bc6210b010afe0b982bf054927c63b48ad513b219244f84ad58e661cc428f8a3a95a7024c06a4ad185e22b3e0de81fe93b30d7c4ec4acd88be116c2d04acb8cde07042e34ac985e20b1a563c9a908892a562098a94958b004c20885c50b9219bc0e34ac38cde1a8a560c66b10a52afe0238049010a19443524abd91da17844904abb8ad216921aec35d0c9619244c3805715730d7c399435d8e5e1cc41ae8986956f00dc0764ab589c223f2559cab311ca17844484ab38ba6175444349878a36261a558c47908da1a8a557c38f0ce61d52556c38d0ea52aae1ad82a295530b843784aa789c61312552c1a303b128f62698a3c95471c3c39f4967826a11944b34aa184d60f52132c26504012a7e0da82ca953b1b4454dc5d70dcd2a66388873e952f173c3734a958cda1712549c5cf0dd12a46329873a951f132c3784a8d8bc61bc2545c37914212a263ed86210fa52a1e2ef86e8950b0c1c37e4a8383460b2a540c4e50e0129fe1b882ae94fb19944c94a738db629ca53dc5f10df929e61b88a1094ef10242d84a75860e1bfa539c3710e7d29c60ce85f30b4529be1b6873e94db192c535c3610e61296e1b1836114b529a620485ac94cf15ac3634a65814a046404b4a638d9e1b9a530c19d0be6297e2b586310b45297636786ea94170bf450549e185fa278252dc64900ad296613e834505411e3e17e826b07a51dee02f877b0f1d295e1b38a1094ab0d9c39f4a538232140a528c3e1082d290636b8a40949f0bbc3804a4d82c603b2525c3510e6929263228056948f17643744a4586b61cca521c6cf0e7d290632f873a947f18c434f4a3d8da61b9a51dc64912cd28e61c689e4946f158c2d64a358812162e2b185b08b0b1614355858a946714b439f4a078702281a518c1bd0b8d28be1418397065528b62a28a2b8cfa1d3a514c25100e5289e2838558944b17ac37d4a2387fe16b2510c2ef0dfd287e19c83b4943b0c0437f4a1b86660ed22dac6550b69286613882ae942f148c39f4a158daa2832509c159075111ae39f846b0e7928462968a0f8db21cfa506c6c90dd5282e13583da94130d441954a0785060b22502c6d30dd5280e29a873e94030fec02b49ff84f60bbc16449fd86721c824fdc53b0882140a4fcc3f7094127de327805693eb19ac3a849f3882213224f8c51d0e5d27be270870093db) (ReplayFast.packedGroup 6 0x2ece364808501061a8c5d8c5cf17531b4c5d84b8b8a0a1cb44218b5f172a2e9c41d885f0a4602140418b8b10b62ea45d986a29753217c3328bb310be215c38386c917512e2e5c586530cd62e7c4298bb5105e17dc5db4bb58dc206b45da8bb78df6132c273882b169e212a5dac5cf0b5d2e2e370808501061a8c2e78b8a974f217c042808301022e9c1ed83dd0e9a0e1c19986a1106e187c38587229767173c37086c917631b9c5d7c4d3107d2e9e168830105fe2e9a393c08501061c8439387070c3e2eb642b86650d412e9e42d882b0d922e9626b8a04973f19ac33288530ace215a5cac72d00ca018428a854a971717dc2f585f1105e214c41f884f035a28d25afc72d00ca01842a84b01806e0762396cba50e5a2e7c4f6885a8e5b2e945af8b950e5a2e2c42f88630a4614141688ba71602216a5d5c705175302140418b9896031b24382808501061ba438e85cf16012e9e41984e10df62e9c2f8884e81df01843f580ef011a03525d3c6cd0e0a020c040873f14e60d9c41d8ae707b12e965af872d1716148c5cf885b10be1dac41988630e0a2e8e539883a974309f41954b9f90962d7c4198b8f0e5a2e2c42f8b9517372a4c5064b8f810201fc16882dd1056138c5bd4b5f8e5a218c5c5885f0e0a2e542918505010a020c03280630fd61edc5c7885b0d922e6c168894b10762e745af86e70b9e1c8438e83330c3e1a7c13d82a30d8e02944b1896b0d012e763828083010229541ed4b9b8e5a2e2c42f8b8f10b61b244318705172a14140428083141a1ba42e78b5f17331a945cbc61f0e392d7e2658b8f10b61cb45c5876d10962d7c26e882a971f148c28284e1171e20ac17786ff10962dfe3b58b7f107d2e5639688630a46141436786db0dae216c419885309c220fc5c7882b1096136c2f586fb17271dac5c8cb4f10752e3e040807f01962e3617d80fc9717019403085150a9d2b6e04180810eba2b6a5c4c2850d8d2e1e2b385ac93ab02bc4ea4b8585060ca257ec3ff15f92e0e26d855e96ff20ec5bbc16309b615625b9c0a5054d252e040807f05a20b5c17188331056032c27180fc8e5b0114024853d0a42212c04280830eb6252c4bf86a516ee173c396883b16fe2dcc42d86cb109e17cc41f882f09b20b843774b8181962a9a5bfcb7f10b62dce27085f116e61bfa5bfca971527136441f494b808a012429e85210eb6212c4a5885b15261b54368883310a626ec33585ed0b9e1d4441f882f071a2df626c8aff955220ea549c045009214f4290875b1686187c321884f1296216c57f86cb1096020403f872d10762a4c3b8882b16f702ac07f477189ba1dc257fc6cb03ae2bfa549c2d1008a012429e85210c86213c4a5885b0d962a4c4dd8b7990a617443744a9385a2216c3658a9296db02ac188494b808a012429e85210eb62d0c27086ff0df62db4341894a96db138437d86830bd61d444298b6d0dbe20ca5bbc75b010a020c350866b10a61b7c368883310b613845104b7587de12925b9c0490f6e0a3414d86c7094a0f941fe494b90ae1bec2f588530ace17dc41785cf0dfe0b443a8836716da20cc0d6894b098a2dc605782b496df2d5c363494b9296214a5b6c0650fd60af415c84c50d8e0fa420b472d809214f402285210eb6212c042808301022db45b486a10ea2173c396864306ce0e341c383dd109e20cc41b82d116de214c5b3885b107e1b2c26c86ec96df09c416882fd12e620ba5b6c53d008a0124290875b010602043a6835b07b1183e307833096d7139453a4b69810a020c35187290d3d2d9e04280830eca2d962f586a296c72cc44274b618c3e16025afc08100fe032c17980fc96bb15c430a4b5b8106020416882d7137220ea5acc6dd15b92d5e00780110af52d562e78ae896a72b7441f4b51835a20ba5a7c1630ab1258e3f587b70ae6258a5a6c08100fe0b4417180fd10552d2e35186a50cd6190c42985d1109d2d2641987898dc21e225a3c30701fd2d1637f83bb00c601841a88a2107412d0e04280830cca18cc3504b3f90ae1c3404280830092011c3b2873b0ca2194c34f4b3d8c42160a574cae9107d2c0e0bc86c695fb194c2d64aef8a2a13ea574c1d710ae1594574858310ae0214041806500c6187c57786f30bd61a043504ae9960615f457e81d710ae0214041875f0dfa17ac4298409136a187c350865315d12c0e0eb88570aca1bdc37c8b030b052c3617c82ca95df1884581876510bd2b86570882b0996139c271885b108620fc36586d30bba1b9a570c1d70afa132c04280830092011c5868aef10be1944570885b167a173c59f86a496830c1437e4b3f89c2210c2e7884b010a020c34f875f0ca6218c42b87070afa2bf45824b3d90ae15940eb885f16671b342c14b2f94d2214a570c85f0d9a215c2b28aff10c6160c36786cd0b9e177c2e8882f10a61bac041807f05a20b745704aff90ae15942be85830b9e174457f4aef965e1d6c5778b329673070c2e64b3583861722597caef165e2cce24d8732965f218c2658b2e9663177441f4b0d95de132c42b861f0c42217c4bf8863161a2cbe3b2876910b620ec36586cf0ee12c7e2238502961b2bbc30f88570c421cc442f4aef90ae132c577885b165e188442f829f05362c3458f4b2f95de216c0eb86cb10ae159414f829b161a160a58fc6cb06b620ec1718b1f0dd9))) (q (ReplayFast.packedGroup 6 0x58c16a8ad1143e20da568cbb306621b1c309850292c7210c4a5885b0e4e13844d884c101a2258a4e6c5f10e01258e3f5806515a210444b189cd0d8d2b4620b83e9179d252e421808300fe2d1443186cf1806217c3648b8f1772301c37385cf12962f9c41d885315a220bc604c5e3107d301e5c78bb9168a218c42f8a5d8d9229725dcc7270996130c065882b09ba212a5c7c83310be2e3c5a288630d921b3c5dc884a980b02941514c038a2a0d2a5b1cb1d10a525de36386150c2e110c0c08976968b0d2c28a885f0d921c9c4258b6316892ffe0088091163d2d8e04280830b9e2f9c429866b0d3e2ffc3188b6297ff2bc42b48bff15e12d1660186d50da220cc429866b0eae0e3441d894b1689300e37386e9099613745c784c3180320ac065883297ff1b1c393806300c219ac2f287570e9e171c3b18b9505820e825fec70d0e792fee309833097f306740fb4bf780c201145fac095023527363db87eb13992fce2b48bce97e3004420880d509912fb633a874e97b31b443734bc38f6e1fac58486c697630c241e94b45907e282626c86f0869728244278b4510b61b2c5f6884b0e4e0d2c5a988630d9e20fc5988b6989b21b9a5a9c75b144719ac3a7434b968a216c425884710a61b441a58843091e14942678b5286972fb45d88b690ca62d1442d88530da2282442785630ba20d2c3938a2309812ec64298bc3168a216c3688a09109e1b2c5f6884b0696211c393872b0eb61da4431883b0a522f645d8884297b3211c3878bd90e7d2f0e5a2885b10a62fb4425884717e2218c5a2885b0da2282442785d10d962fb442587270dd21b9c5e184cf10852fc6368870f0a521cec5f7c0850106194c32a86a10c66215a5a2cbed06961c9c5f78bf110c61d4c37d874f0d062d143984bf197da212c42385290e1e2fbc1a58bf1144a214c36b873a96a3173c2fb8b5097e3021404186530d422d9c31988530caa215a5f7c76517d92a8e2948aa297db0114024852097d71c7404280830c3e188434f866310ad2fa60db85c6941301140248a090a412f9e2eb883e97cb0f041504be386e20ac25f0c6530e792f7e1b382c6973f09f45334b7d89be1bc2504cb9f17aa216c5048b690be61da42e7884b107e2df44174bdd89b22aa25edc48f0a4a133c2564bd986ce0184022837106da20cc41b82830656047404884c294132e7c042808314112d465a885ae97af09f4363497792ee085a5e2c2810d8d2e7e3298847173e1994331886310a62f144254bd58c860214041876517a317c43524bc58a521b5c387873a973f190c3298847010a020c42b8713173e179433586a510c61d9442d884b0d9e2ef6294873a973f018c03286811096190c04280830eb61a942f8885b107e13642f9882f0b9e25fc1ad8afe969315a40ce85e90b492cbe1b6873c9373020c040830113711e2e3c5805e95bb194c3358b9f165d1bbe2f285a08697132c423808100fe0114024884b0a42126c1a58add01ea139c168883f10b61bbc5e288628ddf139c42d84e310861c3c26585250da61cec3298b690b9e1bba56ec84b0e4e20ac5de885b09c220fc421848f0a4a2f445a488630db2132c56e885296931d94292848f099617ac37e82ef16912f462708843107e132c3ac874f0cd62d644294bc98c8625fa5a5c0850106173c5a54bbd977a218c39386e3099620fc5e484e8977b20ac42584cb0a0a14a441f8083010215640b1883b0ed20d6c1ee89e105a22a34417434b815e2ef44318bd106952f4e24784b097a314a426584e317a10d2e5de88630e1e14a405784cb06962f46421848f0db212c21a5c82b09961414270834b0ed22e421a5c85b00c21fac1a58bcf15a61b1a5e7c27b0d8d0d2e43186cf0f6e1fac1a580d112c625ac4298857179b195439d4a098c861a821a5c8630d9e01843f5883301aa003c048834b141220dc5e5c3790e7d28263628a0886971b140318061008e0ea41d5834b065e1cc43048218977b132c3938bbd09c220fc42d8bc997862f125e3c6cb0b052f165e086f097872e3c4a58833177e20ea5e0c5cf0bae26ec4294bbd80c21fac421848f0a4a2ef45e086d30dba216c42984e70eb2035c3a9874f01260af436385b70df92f0642180af099612c25dfc75d15592ef64218525091e02bc26588330dc212c25ddc6e11737123c29284b097332e644294b959096217c5ca839710660e1c41d87490e4e264c42d86d505ae2e6a5dcca930dd52ece0088119163d2e565ca872717662ede332875697672ecc5dac27d06512ece03180470432060c0c086c6974f110c4b683270a052e662b4884e972b1d7c395885f0666216c39385050eae1b24332885717171c1c3904b5f8a0a27f2587c08100fe0c1c2738b7a95cb02bc25a4a05891e1e22396c82b01560bfc07f4727972a217c5af872d10861c9c3af87631096216c41d84cf140a20cc50ac2d7142927f638589fc940b2e545af87270ebe216c3b1884b0e5a210c26787470e96281442f86c915c9281642f86c91076210c36987711056217c3648843099e021404187eb0092011c3db8bb1140a1a7c170882f04f62c3c16486c7033a030c4b586508e4f2e5442f8b5f0e5a210c2918505174e20ec5c588331732216c5db85f1109e1b34393833305de288413d849b05452e6642f808501061b245d9866510ae1c1c5cc86c91761) (q (ReplayFast.packedGroup 6 0xb6016801480d701ac00a402f805e0052021c79f008500063cf800080bf1e9c02f47798f4e1de23bbc7a90eed1e363d487948f0b1ea43c847838f561e4a02fc78d00bd010e3c280428f031e0402147798f06010a000c77900011dde3bb8000935b15e44d64b518dbe2d42562c00d158906be01381ae92cf02044b34c478066311a5b7c09516dd2fc60068bf086bb1da41ae437f8db60dfa625c6db189532362b58c8c98931b846244b7f8db22dfa52dc64314b50afe14282be957f020c55f4a8b8e222a2a2dac5670b69314636786e8987b0a146284b4b85e630f2565c75b16952abe3b18aae934f15d4565425d80f6097204dc571134d006600c809a8183009c06040bf804e02fa205c02b0815122603e8488995f0c0452c4c5f85fa317a61bc085186d28fe2f28a3e94a300cc5284b438eb62d0a569c02f15a510560198414883300cc20c441b8066106a20bc033082d00ee016803a891b0214246426d810609b20b7c08102dd00e6016803882d702040b5499f8066267a06ac02f01a9035e01780d681b700bc06d40d9805e03620e3c031038d037601780dc82db02040b641cb8062072a0e6c0310399072601881c887fb008c1fe41a180420682635c08118d5302e22a8c0a995b063c0cc821899570a0c62e4a578e0a295a654c44109f5329e2048535091e2ba2652c6330e61328e23f84710d45328634e84730d49327e26e86f0993b1c144d14c9b8e0a1cf264cc5350e75325e1858c64992b066c2d14c9382520f5a648c6c50b8d323e26e86ea991b18ec30a84550b41322e0a9832a92cf1cc44b38732991318d431b8056990f083419447878f0e017a642c4350c29320e1178218970f10245c3437f86fe3206299873e98ff05d41944c7d891e12b222fc69d08be1a8a634c30b18d131ee2fa870098f31c1438f47738ee6000263bc17d02f60ca263ac6c50ad615bc10c832898e71c24283871c98e308ac1944c6f87de161a636c53d0ead31ae0a3812902d52a6e2698a9a98d31dac633c5f70df931962fa86fc98c717dc3804c61887e0fb262fc19d14b125ee1988329025a25ea524c647149131760de82c698b7256439e8c5986da227262bcc570db61b8447e4c5791421b644584c558da61b544504c5392521b6447a4c5183860b3a627c5150e66313627e84fb047604b44d48056874b1ab43538c4887470e9403683a298970dfc29cc5390e7d2cd62ba8b34989302e426a84b2988f1054237847d0d3d311612782189887147c28e805698830f341e082c6987f05641d34c3d8716031c1644c3b91820ce446a4c398046169261bc45f091930d62b385ae986709c4618c369055d30be2fb8b40985b061c0ec4c2b8322168a614c271184f1b7c4b94c25806e1092611c5f116b528a60188a28984319cc60fc3990ea130762a289549837007c01184a4983313842514c17873e151c3a94c15903e01ca609c1550991304624786c2981f158c2b28922981b04b4280494f8dc2253a3c3c7ab0f0d302e1f1844697d7007c09b8a3a94b71f5452d4bab88122ea62928ae8973b02640744b97803e008c2534b5b89c21bea568cad10c0e216c42786cb0c1a2ea442d4ad190a62d6c4318c03109e181c42d8727010a020c03180610b9e177c417866b15e21a8c3ab85710ec6171c0de8ad096b72d6c4254b938d961b9a5adcc030c0e216c429884f0d9618343698505099e1b9c42f870510b61b2c2e78bea95b71d741688b5b15b620ca5c8c397059d2cfe191811a95d31b742564add835a16ca4dcc6a90e7525ae3b389b88c0f0d2c28a884b10be183459f88530dba1c9c28286070996139c415883f12d6173c37c86f30be2213c3668ae914fa218c2968b9d172125ae42f8add10c614b45c9808501061a945d5896b0d9a213a56ec75f13261bf436e8add0bb60c1441746078696212c59f860d0e4e141430385f1172e218c603c75f0df52e5e28287270696183459f884b0c0e17c4429885f0dba0214041896b0d3e194c5bf496b8dba18c442b865516fd181e42f884f12d6214c2b1883f08121b7430385ac943f1c1c50f4b7f8e0a2c124bbc7050e3925ae42985d3107d181e42986531326218c32a88570a5a1c1442786cd00c6011c3db87eb0c0e2e5c4bb4607810a020c3db87eb009225ac2bb83fd094a0284047882b0a06181c5bf86a0972b0fbc2c04b098f6e1fac5844b3f8bd62cfc2b8834b0c1a1c9c3638b950ae212ac3f58065082a2fde33185c4972b15c4221850317ee0c9c4d34a3f810a020c3318a3e96ab0c9c3634b3f8bd62d5442b860d172a217c38386fb10961d7c431852d0db21dac41d8a1114f22cfc1b688330ad220dc5ffc2830d8d2ee619c8722972b1d9437d4b558c1a300c42f8b950bce213c3668b54972b132c3068505172a212c273882b0ebe1dac431883b0a5a2d3a5cacc0310ae217c383808501061a8c33588631096183436c8083010a1a8c3298b049643058c1da494b8e222562306c34b0a2a18344a58b2110b52e3e383884f143f188438e49638ed62892306c34b1096252c42d87271086130c4b1806300c21fac0328049161e20ac06a8ad30122287c43186c717fe140c30687570e9e1d84568cb950741287e2618091106601940248a1f06ce0de45688836943f130c048885f143e2d163b58a1c943f20cc39c806300c20194024883b0752) (ReplayFast.packedGroup 6 0x9a43504de78bc61ffa6f2c3e107f927de32689f69bc717ac380440b85be36e219ec4db08150976288833d0e4108860ed81d9044209726f0c1ad1431377e1f18ddd88aa0ff26edc36d1641373e20484b4880310046e74dd98132129a6ebc4e30945375628a84a29ba70fbc2124dd188aa14026e7c491095937366b388409b9713846e4c5e70e012a661b68a98971b032c2728b8c9b7b36f427d4dc78c6216826e2c92b0aca24726e1c0af056137061428dbf8af21b1a081c509020613ba6dec1530a0110a60e285cc881700dc213840b085136ee31c87348abf01f403c855e86f70df41bd8952880b12142028426901718b44054d5384e2354a6dcc36d1b6936de2ec87fe9b6b0ce45904db3899e23f26d8c4d911bd36be005879e9b5b002c3f74da3915a368c43d4dab815e03aa243c50f090d36962718da49b5312d4256808b017d369e32a89249b4b032c1648aa7059a0a1414384a107c200c26d1c5230a5a359c47c4da189c221046a0c52d1a81367e27084e710dd3676229848c9b37136441e4d9987f212826cbc7330e62193c4c34d958caa24426c9c17b042d279e158873f015e279a6c8c8db06d222c26c5cd8b11ad363e6c681c3099214ec6c24d8d8386104c6c241dd80ee01ec0ee4d8b90b61f841ae4d898af2082c30b4d87817221926c2c00d001200c26bec5690c6235f26c1c56b0c7a169a6c0c037085135fe2b48d7d8bca168a6bdc41109d135e62f188ea989b1ccc626872e989f18fc39849a98a2a1ccc397823b172e313c4d486390c9a015c09681370a02129c606c477181526a628a87330e5e08ec5cb8c4f181a04dc02b89a90a02023c6784c0d847614545cb84a708c60ff402b83e3181935de467881b114935d614386c69ae7148c05789b0892f125c3bb440b87be102a6b8c5e111d135be42888150efd35b62f188e29ad7136c6b4c037083f058c075441d883e10742ab4d6789c6359606584c2834f06ac0d38610890f121c2ab4d63959a12326b0c0cb0591357e0d68b189abb17c44e54d5b8d36356624185569aaf159c4a74d55861a1c0a6a9c3790561354623e84149a9f15a42f385c49a9b0fe41f64d4b88de12326a4c37d06f61dfa6a3c6c50591351627382fb0dfd1e8627387a09a8717ac37e4d4180fa01e42ae4d3f8c661cba1afc35f0a3e147431f89d90e6134f648688f30a4a2402423c847001a002400587929a771c4438b890a86bf1cbc399835f0c7d34e614281c88f430c3437f400180021e8269bc7110e1e22e269ac71118b133ae6758d3511fe14d44784d358a5214b44774ceb922e23f4292890a98b331646754d33840e1862698c4a507c21312697c9130a0e241a696c5450a8e0032695c36906720eca694c21512f5349e3f787fb142a1fda692c0ad06b20a8a691c0b909693486690888105ca219a690c2dd05b6219268fc8ab0c42229a68ec88d09b2221a68dc6e70d9e1b544584d19922e141c4854d179242177c44c4d15829a05aa689ca4900ae34461fd85a69a1f093c1298184838307042e64d0d876224aa685c2151912185a684cc890c29341e03884771a0b187440f82169a071c2c38388c09a0331543734cff88f611dc1f64cfd806600bc2624cfb82ae036a67cc7090e0e241258cc5670dae2c6267bcceb18b2339436b88a899eb0db41bc889c98b31cfc6728c5899df33bc679c92f0c422482678c153023533be4978ce7124133b6570884e95af303c56b4ceb916629cc44d4ce98f9e1e9c673c5650b0130e60108c3899cb1b6c5e54b0b9242226449488b10ac61b7c5854ce380da1542670c021003e0a9266fc5790a9b09fc36345498a9a01bc2a44cdd80d6019c2a84cdb8d0e1a3c30a4cd98e161c144634cd78aee1b1a66ac15701ad32de65b8cd399a6136426f887299a7238426e886c996f244c43d84db11d132c665b8cb099a3055c06e4ccf8ae61712666c27f0d8e05e41504ccb85460aa413f81a0807701fc01d4cc9998e220416a8864998f0b7c1698866998b243426e8874998724342838900998321c405c88a2996f32dc47884d710e532fe54d852109412a6e252813909411c9e3938513153532f606882c899771c2438588b8997308a430b4cb7899e13744374cb58fe6133c00a4cb38f26141c3f949b5801e0a044da4cb1922623e4268887a98a3008400f82a8958b00cc01885cc953713d428b881f00ad26d60528973854a0a8c11b81a0904f110c21d84f507fa1282411c36905a60eca40fc615045e187240dc6df102f09c41b482d312e5204e4a6856b07f6111430a480f89a21e22405c18b1369201e3688a9a900715cc56245b58dae16d23ffc6c918a100563e580148ff71f143ff47f78f7e1fda3f1c7e310151fce3e888028fdf1f843fd47eb8fce1fca3e7c7dd0fdd1ec63e387ea8f571ee43d547a98fb21ea23d3c7d50f4d1e7e3dd879e8f2b1f0c3ca47938f9e1e4a039c7b700e51e463db8790805b0074016403b803a00ea01cc01d007101ce3d88072801b0034039400b801601ca004c00900e5005640380148fff1ffc00a47f78fee0052405c8230029200e40780148ff7207c00a47f3904e00523f7c81b00291fae40180148f571fbc00a47a9902e00523d3c81300291e7e3f980148f2b1fec00a4793901600523c8c7eb002901a6034801480cf019c00a403380660052018c0310029)))) (q (q (ReplayFast.packedGroup 6 0x391e3b28a249c8b1c3c2948a729c87138c2524e418bda171a71fc213066138f612a83a89c77084c1cc83309c73052406e4e37849e0cc271ac1c70b991f6632d87868047008c01085cf0bb21f6265ac4cb1419323e0118021187317cc2d4479d8a521c3c39f84ef06ce040419547798ef21e72550c769154100760018005000e007461c87e2929f0de41388e1e803b1f4400e87e70f7e1b6c00b801f000e00140018021129e0a943f782d105fe1b2464787aa803b005c00f8021003a32ce15283bb054d00763b1801d0ea11e4e3b1874e803b1efc2488793000e0014001801d0fde32cc65a86d5000e00140018957187238b650687e299670e442a38753002e007c01082a5079a0a9a3eccabb0fb1203e36a86ec8f97150c27d401d8722001c00280030ec21d4c291854702ae05343e887cb003a203c3d5401d803e007418680f4929f005c00f8021129d1e4e248879307221d8c3a94793800e001400185430a8e1e4a61cc017003e00841ad82a6967f13643e84957802e0b44670494f86020a923e1c3870ea51e4e3c9848f0f951ee61a2832886fb13ec65941278e220df4640404b876e049c1d94017800e001400180170fde255c025894f0f721f8c3b487c518a21bac00380050006005c3f782d7167d1ee638c8c39129e012c4ab8007000a000c00b87ef0eda31443e186e705a21ee261cc007000a000c00b87ef00961d8c3e2827b0f7e0b5c4a78c389c4f084c30b494f800e001400180170fde1b5459f404b800e001400180170fde012c4a78e270d9e1b543f387f705721d42713c04b05a230e64ab8007000a000c00b87ef0d8a1ba42e78c390faa17743d8494f80960b4400380050006005c3f78023003e389c3f386cf129e1f0a597c711165d389e02582d112ae001c0028003002e1fbc3628023004219ac3d486d11c5a169c7134e2d800e000c002866b0f52005c3f786d112ae1b143418c391c4f1f542e886ed18a3008c00f894e92af001c0028003002e1fbc362802300421b2436587e30faa190c2d3494f899612923e1c007000a000c00b87ef0d8a1bac37886cb0b9e30e43ea47b9800e001400180170fde1b1400e80210b9e30e43ea85df0f710efe0ac8153065901ce0aa80f480970134025827d04f6314403987e70f860d941df8023003e001c0028003094e14543c985290fa11f0e0398007000a000c00b87ef04f61efc36a8c51003a00841ad87e30d92306c26586eb1a360b6c2e787b98f7609ac10043bf800e001400180170fde1efc36a8e2680e71f0c00380050006005c3f7827b0f7e3144199804b003e00741df894f0a8a151c3e880730ce61d441c787c51c3a0b5c59087b901ea12ec716494f877e001c3a9874f0cd619cc338807302aa1f7620b84c8877f1f0c00380050006005c3f7827b0f7e1b54137801f003a1f2c1df87530e9e19cc33880730722052c0aa87c501ea0b5c4c687aa877f1f2c3e1827b0f7e3144025801f003a000c66887dd129e1ee407a8e1d077e1d44248c6730921253e00380050006005c3f786d504de02e416e82b08fbb148c3e58007000a000c00b87ef003e00742a1814d196a1e4c07a89568f8709ec3df827d0f86314400380050006005c3f7836706d20de43fd87e706b61d443a987e30cd619cc33886650d921ea403987dd0a8e150c2b387cb0f26123c4a74e3385b230a2718c5c51c5f172433781c693cf1b6c4f34e2d8096007c00e80ff01f638a6064816c9c4706b436f85ae972f0c3c37f40179c46008c00f801709492a4607f80fb029205b200bc4cb09ce005a027ca910b89005e3e58003000e00145cb80170fc614543c9848f0f561f44027827b0f121efa59fc27b0fed255e50287aa892319c4039404f800e001400185230a5a14943f384910f25005e5cb87d10f96012c02787190a42005c291852d0fce12463af8e2c802f1f2c3e88b970096013c38c85211836001c001800509ce1eac00b87c7099612443d484090dba09ec69187be8f6b174c2b184938812255a248c7cb09221f9c24987af8ca62dfa249c6c50096001c00185c5082a01bc23d84750a0609f408d44918d8a012c00380030cd6171420a806f0a8211d43ab8b3f0a05005e71484cb0df21bcc2f585f70faa001c00180050f52158c3e386dd0b9e1b3438c826f0f3e38bc3f387050d861244249852d0e0a158c2048a410dba1ed43d78017096a16c405b81a69c5f01340258e2d0a82150c039867318421d441c7836518a138b6003804f132629f43a986730ce2111c0398e2b82a2140a714c6c50046008471449bd85ea26f2714c5f10b49389e69a87c29c4b11dc2804e2389c2306a710c2d51c3f1b844c64e1d829a05b231ec52d1a6918ee31e863b00ad386e1838e1981560a8a70bc05300a21942259c6dd0965384636e8e109c2b10246244e1386c20d8c02b4e118812383e2ed85b09c1b10241d24e0b82221402704c0b910fd381e195822d066138165d0832f049a320a701c19d0b45380617789b7058e02341ca80d69bff0e5c1944dfd8e1637ee30288ba9bf3212c00580090fe52f7e0d18bde97ef15c45fb4df785de0b1a6fac5450cfa1d5a6f9c14f01a937c62b985750f9d35763b58d5c9403128c252813b140126ce69289b29a0b1b146824def801600340174ded8cc6171a6f5c4c508f62942377c3fb0ddd37661f78dd89bd3) (q (ReplayFast.packedGroup 6 0x1b1465a82d105ca20bc0ce80a5054932d65788e8b10b615a442986d119692e3e745885b0ad2214c3688561107e175c20485ad0ca63b3259ec065171e2bc42b68e8b10b615a442986d10ade1e4426586c9167a20ac375856d0ade1e442b48e8b10b6019416e883301a21f72578c4cb1d16216c4278af116c715c45b14b3d818a1f72578c71915e2213c745885b0d92158442b81d716792bc64278e8b10b60214041807f0b9e17442ef8853105e15c45788ec7157e1a7c2df81ff05fa1db25ccc6c505e20b225c7ce8b10b620fc5c785d70bba2e625c7c83f171e3b244314ecd810a020c0248eb50b1e164c34f4ecb907e3a2c42d804909be20ac25084a301420f9475a856f0f213b26745885b0d9e1b2437384d910952e3e38c8b8f1d8e3afe4298ebf107d3b1e02380490ae215a43284ebf9d16216c2eb86c9109613645ec4af18ae215a45784b8f9d16216c3648ebf107e3b1c4258ec910a615c42b48b8f10ad3b26745885b09b2173c3648bd89d8f20fc75f85cf1d16216c3648ec7147a210a4b2c96509413b1e031806100ca14f4423850710953b162698b589d7f0214041869f0e8e1a92745ce8b109e15a42b585f11d7e164c2b7856d0f22181c761c0a5094d3afe042808300c6019434f86a50ebe1a02745ce8b0c0e01242be8ebf19da15e42bb80a50f213b060d185b09d7f3ad42534e8b8c0e012425083e51d160ff256bc6cd15ad3a2e30384a107ca128c031806100ca01242b4856b0ade214c20b84470f2220fc04780a1011a140441584c5108e210c2478e8b0a4a212a75ec6810d3d3aee1b887429d7304642804eb7839a07ea5d6c0850106187c3108bac9d6b0f941fe4ae3810602045714eb387ca3962758c08300fe06f417b81fe86970fe43c880a5094637541a54eaf8156128a756c3e70c293aae1c08ea902562572754c2e905453a9e13e827b113a0ce444d4ea584d61a72751c5f705f21bf2750c351176937764a68ddc9d3f226c4638d5f11813a76165802105913a6e36b8bfc9d33085430d4e91854a0a8409b8e909d2f09f41508e95869a0d3c02b4e9384fe15bc15282a10b46169409b84631d2308ec02b4a5f8b9e297a4c2c5790c0608e44c2897a9d1f0a2414587f69d1b17bc4e94e8b89aa2d62744c56f0b4d3a1e27084a0892f119409d8056892b125424b4e8584fa3862741c2450d3d3a061a987309cff1ccc3978355147539f62f68e7b8376171a588c6cd0c562c42405c6cd101539e63b58e7907ae059402b4e798ed639de13483d49ceb151c739c3910ea539c633f838f0ea139be419800b001200343fb4e6d8d921c842aac555076939ae13f82811ca539a646c88c5186222ba733c2810ae209fc562827b04fa34141f385c50b9a39962f681c69cc70294056811c9c4b389427e4e619056002c00680090f55397e0aa80d69cbb26cc37082af056206b405c8876936723d461488b68007000c4d94e138006384a6f7c0031bdd27de00189f68c77000c31d4c4f8006313a1afc00306bd28060018a00989b000c6264d978006365a6d2c0031b4936360018d8c9b0b000c6c24d8f8006363a689c0031a25342e0018d0a9a53000c6944069800601a266ec00319b934260018d088e4f000c39340678006019a017c003005d01ae001806a8063000c0184cfd800633f2019c00300652b160018ac492cf000c4b34c438006310a524c003149125ee001897a9913000c6444ad580062b5251dc003147527c600189f093b3000c4ec435d80060d724c3c003130d26be00189ae80af000c02b463f800618fa4c5c0031315396e09d812f0659396623183fc9757123c5d54c998e1e3262729c0031ca5395e38785290e81395622a84449ca7138467e4e51825a046a670c21d04793146115821697f30d6c3b48bf90c961cc25fcc76906b61ccc0018791188525a6097811c92af0bf45fc47d58ae219d42e6470385a21bc20c5c2a3054e0c140d0401f831606244b4401d85e20b3200bc0b901cd001e2fb87028007314400140058ae219dc7134003803a005c4ab801f0faa001c002800305de0bac6704e4f8cea1d42726c14f01ad28c62f68a309c5b09b46234ce18fde1e7c2ef86f0991f14fc2614c1b81a60b3a5d4c3d70d2e0f4a590c48f16412cfe1c580d6950702bc5414b218a6a12c252dc5cf0de1280e28284a68fcf0e5c3a847e18e1e280a3e8c48f17511f1e3b086fc8f8b1d7c37e4017802e33823dfc4fb028711fc30a41418282050c39f404d858a1322011c7570d0e1d4a010c2510391007e01187e1003a005c00f802105de0a92011c7c7000e0014001804d0f3e008c4ab8b3f0de11eee385871e8f6f072416744918ec60e343a8404d803a005c00f802105d60a9200ec0170f6e007c0038005000600843df89571836132c00e87ef0daa01343ea82a709221eec6478a5b1c5912460038003000a01343ea801d0fde306c265895700461bc2026c007000a000c00e87ef0d961efc36a8c1b0996255c375401d809a1f9c00e87c50f7e0dc40038003000a005c00f8021054a0c1c3d582a70666255c3e8404d9836005c00f8021054a1bdc00e87c50f7e0134003800500062c841b383690f2a1d4461087530922199410c815306612c860038003000a005c00f8021054a0c1c3d582a70666255c00e87c50fa32c843e84e4b8a4629ca724c351054d) (ReplayFast.packedGroup 6 0x212c16f81630812136c01b8b50901f011442789cd008a213c2f88b0f00c7011442780850106018c0328c07101e20ec3b589c50d4a1a8c3188680901f212c168882f107e20ac01b816305de20cc425883f09b6181c07680eb013202e460c88428f231dac6aa47798ec21e820ebc30f18cd01160eb882b161e01123bbc4cf173515fe0ba81a086871de41a14081819628e2022c04510c602043b1883b101e216c2bf87910eed1eee10a86168f231e44022886301021d8c41d857f10b61b444298b310bda2bfa3c8c04510c602043b1883b0afe216c0eb882b0f221b54368883310a63ac45988afe8f23011443180810ec620ec3c8857f8102216c0eb882b008a218c2e785d10bbe214c4178eb10ec620cc41d86d51d9d020642d804510c602042e78acb157d020642d880f03ae20ac0228863010602044b5885f0afe2a4c57182ff0f752a4e0eb882b15be20ec5498aff955220ba56fc4cb171e3aba549c1d710560c0c5988a9305ae20cc13d880f03ae20ac3738b1d0da6214c42181bd01960b2a549cb310de129160da82c693770da4596496b90b6212c4b58853008a218c4dd883f09b217b44178c03148a2bfa4b5c84b15261b44373880f83ae20ac3658b0f10b515fe0228bad10c5075e40788530ac60114431884b03ae217c366857f12d6217c366804510c62eb45958abe8aff075c42f804510c615fc41d8763101e214c3668bad157e173c4258adf16cd2b8e1a28ae28aff075c42f86cd069615fc363827d196a20da2bfc80f10a6011443181d710be2eb43af885b0da2212c26e857f16c92f66332876316870e1c3a8496b8ebe216c2c2c4dd162d075e40788530ac60114431857d18062d0c3ad872f0e66187c41f85d30b0a075c5ec896b0b012f66365885b09460a6c37f4585901e214c41f85d3008a218c3ad857d18061cbc30f8b430b0a25ae1f7896a957f0114431857d010a020c3518665157d2d9e42d84dd17b12d9636686e695bf061c366808301020c0465787bb87ba20dc19987ba948b1d745224ad189ba2c72407c80f107d25ae2508ced094d203e4b5804510c61cb442d880f0ec620ec52bc2e316f9203e02288630e5a216c365866b12d6212c26d808501061a8c2f6882f05ca295c407883294af020c042804510c619ac350861f0e5a216c365896b15a2160c2c083ef04f6295a568c04510c61cb442d86cb0d661bb252bc57d0b562b44250898f03ad25ae02288630bba216c396c75f16c901164b5885b0d9e1b2c022883b14ae217c3968ecb107d1cb6425808100fe132c26e872c94af011441d8c0315bd25ae022883b16ce2f0c421884b010602044b5830110be295c1ed4bef9a4620ca5e1c4e114392d9e022876b107501160228b5586962f3a5a8c0ed1bb21092113c4e71bc50896112822707712cc6549884a95e3034404b4a87813203b24d5c5630b5d1fa61a586c68f6709ec6fb479190b61b2c3bbc84b0dd21b9c26584cf15e101860b981a0808f0b84024404590661b6c3c8882f05a6011c03a8853008a018203ac6db0ac617544d54045808e011441986db06e22d9c3318bfd10ad011e0238853008a194c5b388330db61e4441782d300c3216c024c6cb150d011e41986db008a1e4441782d317de1d94030404590661e4441782d306e20eb439c80850106217c382804516aa1a7c35085cf0eda1bcc2f586f510a620fc2b181ad008e197c33086db06e21fa4040807f00ea1ecc53f82b50b6209cc13a80af080603f43bb882b016a1e2a023c5eb16a2214a022c85f10661e4441782d30db615f402380490ca20114030cb3110b50116419884b06e21c145aa806100c601947228847069601145e14b558db62f82022c60706960114008844309f618742808b5519e11e462be834b010a020c03f8063008e01243c886531da2216c2fb86a30d3e1d94328830503fe3b4c0e68e670d8d3b4e041807f040205cc0ff4ed190661b6c767c2d716612de61f3841696631b2c59886e88f233b3c42d883305ae1b2c36d837100c601841a58065134632743a18bfd165e1c3c42f852310ae20dc4238c030c6613ec27e844302321e4410a86170cc62de2767c8330db60dc43038bfd0e7a215c382885f0eca34fa4c6c6db13193b3636486e69d97020c03f86e7141a173c2ee85e305a2213c417819d04013b26382873e9d8f0b5c15a4d39859234e4166472586661c925b2c085010619ac5b24ebf82f60cc275ec2f118b93a2e0cb82a6996b1c2c19c871e98030cfc1d94b6386e226325a6c44309f5251e2f4894695e30b5c5a682e31802210a570c3e9082d2b7e3b48a4492af0b3c0f582c8869701241a58eb515e2217c1a58c03094e213c2508ae11d16216c2658b6286972bc442f856d0ade1e44052834b0b1e300c253434b8696255c745885b196a1bc21a5ce8b10b615bc578885f09962e3c1a584a092af3a2c42d856f0ada1e4405285690d8a0b444ab82a51056067456f4cb58ad215ac578885f1d16216c042808300c6019456586431d792bc65788ebf0b5615a45684baf82320cba5c7cbaf0c192bc65788ecb15e23a2c42d86c90092128475a8e8b10b615a442986d1167b2f9c3734af195e215b42b78791167a210c65a882b01422e3c25349578106020403f806305a203d40618833039a0b6c16b882f12ae20ea65acaf10ada15bc3c88e8b10b6))) (q (ReplayFast.packedGroup 6 0x267a02bc04500ad18fe022863e931701144c54969865e0ca40a88968948f1b445234f0f92121f8449a4f0d808a20cc004800d001600cc2e54f0b8c661862784c0450a2e144c02b4f0781563c1609a84a29e070b8c26b86f09de70bb40558ef29d9f01147674f018ada15bc3f74eff808a384c3988efd84720a9a6d6c045001a36b260ac0450a82150c60a4efb8ea22de41674ef988c611942534ef7808a067470185a508c63a4277ac8a5035a243a0e5c56f0ad2072a5f1c6af0d4e2f8a74ac0451d293bce0228e19054a000c778c2371ddf04ec1b24eed847608e41544eeb814e0bfc6654ee9820e025a773c0450c7e185a6d7c045001a36ba5c7c045059617245c785c69dcb0b8c37849d18a06274427d8ee3825e316a770c08d01a9322e0ac8c8a880f101c24284269dbf1b142e48ccf04a6071a76ec4cd16b13b6e28985008d731ae476cc52d0f113b5e76a89350e12242a76ac7050e1e2422769c61b0c2a093c10b4ed1808a002c004800d0f293ace30a8eb30c313b3e01c81f69d9701143328d090c321d44759c5791d63093410b4e0f835a383a003c30b0ed6001a74dc47507ce111274cc013087e086273ec0d1059d343e0c88d0e9c9b1054700c01101ad37fe33f875698b7053c62d4df38bca171a6f8c111065d376636a89509b93033c0334d599ab21a8a6c9c50512ed36162368d9c9adf08a41364ac983722b226aac505143d35360db81fc9a6b07142e34d238812195451b4985808a110c21d81110232015c4c2806894ab1c1452a4d078caa01d2676c7050e7533962048a36997b115c2234c678a0613ec097811a98b7024408d4c51808a1d4c5c7874e98130b54601c3691b692fbe02280091bdd2f9e0dc82c697ab0be4198817b03912f461ce8bac9783151433c874e975b19ec3a84ba3808a002c00680090fc52e3e0aa899e96f3094c419c04510652d9e02285471a5a002c0048e6f006200bc167463d875a18f25b2c6d716a92cf616a8b3c95af17ec56b4b098dae2c225b1c2871979007e022812b00ad006e00d801e8c7b1b6431e4b558e1a2f325a8c4dd169d069e01481a6967b1b645b14b3185063802596c7d71add2cae1898d3496471c4462d4a7f8db629fa12ec70b04b91bbe32286ee82071c5c0814405899a1012590c47f1a0d2c3e3708d229613159c591480b8baa202a50fc6cd143d2bfe32a8e9a95ef19bc73e47e18db21f82576c6d9164107062ba81c095c71c446724adf8af23a6256ec2831bfd2b062b68d4c957f092c6c94a8388ea2de22c9c5931d6528a60ba8c5090c702446f9485f8ae237c242dc0450016002400687a890a701140058009001a1fea427c0911c99212e0228009001a002c562483f912a06f4492483b8142025a41bc045145120ce0058d84905f0ba41c682c686970de450c401782c6005a042c1a31431020e5f0869e808b011441f404f81d62a0c0ec4045958220bc42f884b10b6214c55f875f10c61c140418085008a213c2f8869f0ca6013c41d834b165e1cf441b837117fe20ca560c84b10b6214c55f875f10c60d2c36d8bcf1065212e4178853009e021404186e31096173c560876d0d492b0642980850106173c2eb8ac10d3d20be022884f17aa216c4258045109e2f5442d88530696173c2f18e03105d212e425804f107613644298045109e0d2c37882e114e220ba56dc2890d8d05760ae8af6809f013c429876b009e2afe022884f010a020c5e8404f809e2b6c55f885a95b7214c42d8adb0d92217c1ad8c030ed21cda56dcadb06b61da43984adb90c6216c367884b09b23b2c42f4acb8a52141c2ab4abf909613645e08adb0de12a4e2538a3f852e1b1a4e2c283072e0b1a42bc27b01960bb41654853808a213c321804f809e217a421c5f1137d18363828a7880ff0fe4253404f8c1a216c03f804e8c0f17d4032407f808a213c2fa808300fe181a396c53114811836306804f008a213c0ce8b090e5a20ae05587af86060a92396c72d10a61b4442586c91056137459e460d8e5a214c36886c9008a213c1fc87af09562f9c30689648fd302ac27447af9096210c267872d10a61b443648b3c8e5b013c3f48045109e2c241fc8b488c0f067457640ef85fa0a82032c4e7061e1c02031c6c90e39013e41787af009e302442d404f905e1ebc4e288530b9e01144278a3f0e5a215c431870701de20cc6ae883b009e372417d8062809f212c417834b00ca132c27384e11056210c16f81630db214b43038415009d181e4178045109e20fc41580370c0e0fe454384a681df1ebc2e7882f138a214c022884f0e5a218c15580ef147e215c383808501062a4c32986a30ed62e8a077c6071096148c29688431832138438080ef13612a4e41787af138a214c022884f0e5a218c36d8a3f10ae1c1c39d49c58bb620fa3d7cb550f5d25ae1418a668f5f1ebc42d86c9105e20cc36a82db0dd1203e0be81c68f5f20bc40784e1108625ac42987af07fe011442785e706961714329884b0e5a2dfc43147af905e203c4b5885309c2210c425883f161e20ac26d80370e5a218c29686d9084a0fbc5f78045109e1cb44318843161e20ac4258d5d10761ebc16f834b008a213c2f385a5030e20fc01b8aa50b8d25ae022884f107e138442184090dba021404185f112d620ec3b58d5d0d4620cc3298adc92d720fc587882b0c0e) (q (ReplayFast.packedGroup 6 0x3de42644f8d84f63e2c16785c10d8d3e2e13d8f7981a23da43634ebd9ef223b26bcc66d0cde2fba50dc5cf163508d6351869b046a09b24d2c27b0da2286c1cf8ebd01a6151c51c82cf134a234c3ab854701a6170c26449a594360e7c75e8547134a09ec06982c905d61b443538d791122225c335897118da220c4458339139e22326bcc0c70dc632dc50d839f1d7a151c3688f8b1af23e0c4874f8b94360e7c75e854704f6034c16482eb059e01b47ac866b03923e260bf86c69af3286c1cf8ebd0a8e1b446bc8f83117d3e1619989ce9af31b4450d806d073e3af413d80d3059e0b241758f891af23e127c4cc6d0cd607240bf8bce9f0b0e7c2a389031f0719ac3ab4f798bc62df26bccebd14361a9c7bc839f0a8e269413d80d305920b446bc86f0933b19ac4ce4f778cd61d8c3aa4df588863b4a60ec27b05d63172511c411082600240194a1b9bea0e741cb8367143628e406386d10da6288c43b88f511a6243c45f885b05c630747bb4a239bea0e5c1b38a1b1472031c3698a2310de232c4788f831f0a3cac47d4f87801a002400580149f0b0b8c6da88b69f070b8c36988b706ce1d2c5a98db511f53dfe13d8f7b85d63d32511cdf5073a286c51187490e9634b420984c89a5b3c3442585b90991288e5118a1b04f637d47bd82cb05a228e41ce839706ce031c2a28d2d1bf200247688853001639846da8f2b0fc53dee51688369beb09ec50d82cf1472031c36886d31bea148c7c1887711ea234c48785450a7a20cc5bc89030496058c26e86d10d4e1d443ad89271ef63dfc1944f838a460714419867d0a8a150443788ef0ea21d6c47888cb11f6141c5a84df584f6286c6fa82ce9f0307146c684c89ef73de445f40c1811203026fac7571bdf19c45bc4a1b818e1b4475e80d11bea21dc48784dd14363dec6f788d302c63dcc29184bb0a7a240c7bf8ba1023a04ac09784a29eff0d4451389269ee73dd47ac4def81a209ec174895d068a0b1c635832918ee0f4c1258229005e37bc10c8d2d1ee53dee50d8df51d7a0344063827b0da23dec46982e9058e1d8c7ba87550a8a2fbc12283db87aa0f6c7bec35902d53dee3688df5121e3af40688a1b0da23dd46368903117e1a9c3a8875b124e3de619c89ce94371b446fa80c710ee02bc13d8367071a0af448788d302c60b8c26e8a1b0546039e04c80e69437234c1718a1a9eef36d44934f758ce619c46f74f738cf21d5a798c27b05d62f9a6facebd01a23db46fa8f690b9a104c25f8f3117dd3dae3718cb70de13da62ba8573005d37d675e80d1058a07146fa8dee9ec339642534ebd818e1b4c36888f510de09ec3718f6b1ed2232c1c68ebd11120b947b04f6b91ba173c13d85dd0bc623cc444856905d63bda7b4c6d3018e21bc17186e31ec332c43784f5d88de10527adc4e90945031e13d82ed1eb63d747b08f69018e3dbc6f78f6b132e01aa7b8c19705493dbe0e2839d058d3db633e867f17dd3dae13d8f671ec13da67b08f5d05da09ec16581c300623d9e2b986c69ecb04ec2534f639a5a13227b0cf5b05da09ec36886d311ea35841ce839f10b615146b34f5d9eb60bb413d800f0186027c51c82cb05920e7c7b08e9d012e3d740f182a49ec3027c061827b05da0b2c0de800f04f62fcc4b94f5f86720c5a7aec0f5025205b27adcf5b05da09ec36886cf0da623f44948d6110ae032c0e281bd03863d74018809f012e00ec0a880f51b1e0e9c0b4811e9ebb1b3c36889290da623f40658411154d3d6e176827b0da21b3c3698f5b11fa24a46b08857019607141ca8d8d154d3d6e176827b072e27141648d61018e030c47a81c518ba070c419802f081e19f42b98f590ea2333c2a084771eb60d341a7811d0662336c10c4f5b85da2b74517811d00a2029c10c82a90c2a166c0d04f59872e1d5a7abc28104fe1faa7aac6190c2a060c10b47d98cba1f627a9c3910ea13d4661087510ce22fba7a7c0a705453d360de82ca9e971a5c347823c9e930d641ab80569e8f13f427d81110876015a7a2c81f157d3d0e27084c0990f0d4c6434f4185f21c0279fc6d10daa22a279ec2eb04f63a4279dcf3910d60b5c4334f3985c60b7444e4f3790f20b8c46a4f358e2a1c4c45c4f2b95aa3cac799c7310e5e14747094f31873a37fa797c18f05413cb6399872f1e5719247094f298666376a108c21100153c9e33f87509e4b24ec3784f23865e054408e434786920d1c02b4f218e6a3c7e1aa835300ad34464fb8d109e3b1d6c73f4f1b85422db41534d518b8e35442e44f1986da1f8278bc2d304e6069453f4f1585a21ba2789c6670cd200224e7c4eb1976273a788cf11111e176448c4f118ba2177c4484e79923e177c44b4045808a39e224bc045092d3a460228e909d2f011474b4e7f808a39fa749c0451d25000e02280029c2701147094def808a37ba4fbc04513ed18ee022863a989f0114627435f808a0d7a500c045140131360228c4c9b2f01146cb49a9808a26a26c6c0451b19363e0228d8e9a2701146894d0b808a342a694c0451a5134260228d08801701140054009808a0022006c045001934b60228d2c988701146214a49808a29224bdc04512f532260228c8897d701145f54ad5808a2b5251dc045147527c602289f093b301144ec435d808a0d724c3c045130d26be02289ae8073011401c499f808a) (ReplayFast.packedGroup 6 0x5640a884fea0270e7c1ce800aa01f04ac08d4fdb9fb6403c80b9012a03711e43505019927623a447c84cd1225405e037807107562e262b78b88a02b031c373501380de3f6c009800f07fa014c08d8e2494ef314c47e892914ee23b2808c5cf1b671cfc6d9500f9fb601c4037854109f610cc23c801307fa15bc36382850e9e1d8c1d04fed818e3fb447c4d018d923402806cef51119402e7a4900985d20a827f6c0c70dba24927edc28912ea0a240098fdb07fa015422a845b16063fb2803c92f126a2b5c4904fed89f611fc712831d051232bc2fb807104da1a8437a82a09fcb246c479891911c63f762048b0898a73f7462988fc9fb7389418e873506ce173c7ed8fe50a4614ec23b8adf1b6640047f685ed18a61cfa802c6e720071b248014fed9c4a0c7439a8fe508ee2b7c2e78fdb0a7636cc800847108fe148c1b38fed0702315c39f50038d96247a800c7050e1a24b27ffc3c507861a827f6c73500e2004c7f6805507f93ff617f8e189ff734843784ff992562bfc4924db3926624d46d98ff7818e3b326d3cda712553fd648d865512313f6e0098fdb12bd3fce4758ec511f53fc63648d1a9fdf24cc4908b93818e2e4a7f6c26d1fd71db43504fe9860a3cba7f3c30505413f960098fdb09f53f8e49a88fb0a5a24527ebcfd711e53f86487852d11e9314e36b8c52981f303c48d856712313f7e3828707125d3f7636e8c529fb710cc1fe4fd991f214b44894db3922e36cc4994fd78a5a243256dc57515b53f567ea86e10dbe23d27eac8a10dba22a27e9c0c7115a1b8447c4fd180ae10ec6844df184fa185c31a8c891d2a37c27e7c155029e0cc27e6c14f012203727e5c19d05fa0aa27e4c569098a130c23d8ae08b5f06ac32c85ae96eb002c5ba4fc784d617b40ff4e4984fa39227e2ce251816140231cc5151b2e1cbc31c89f7025a04dc7e1ce250a02302c2534fc18d421a6c12182290be609b27a7c0571e923d3a6a6c18f1a993efe2f98ef69f7b19d43ab4fbb8d8e09fc14080329f731b141524a8f8ad206dc5474fb78ad217142e685e9038d3ed679d86f09f67138c7574fb189c6315405584a308c2310c7098f3f83320aa262ac0ab1c851b5606284c88d9f15a42f485c6819f04b408f40c78d9e1b5406388b118aa3cfc33580cf113a1d8c51687511ea60e3c7374faf84a2071a7d6c8a70bba227a7d5c5471f553ea62ba85730fed3ba63ad8f2a819f031c7d486d5019e229c44f85dd1dd13ea61d686cf0daa031c4588f3f0cd6315416882e11e7622042f68fa90b8e172c36285751eda027c0628097054a0a8c0cc812d1f5a2d4c3ab831d06c93eb62a384b902da03e27d4c0c70daa0b8444083ad1e761b3c4588c551e7e06ec0db8fa90d8a15cc2e087f7013e031404b84c902a63eae2a288329f53031c36a82e111023cfc0db81bb0bda0eb479d8c550d9e22c433585c51446151c06484e30985033e36a80c71e7e315436788b10cd615a42f285c70b8a104406782d105c2220477b81b705021fda067c0cf018e1b5444f8ee994122292067c0c718aa3cfc36786d5116219ac2b485e50b8a104454a85c7113e178c4408af7036e39bc3fb8547019e130c2f285691692067414089af093a3ba27d3c15305060cc4645822d04313e962a385451f4a07147d386c5050a3db42e64fa7838a0b3c60d84bf03813e961438009038a39f27d1c28500cd3e860dc82ce9f3f0e741cf800c9f3b00342068f629c8319ac7204f9b888618527b6c4110065306e60d82cf1cfa3db47b486d3005d306e1cf8c1a9f2f0bdc01d80f69f1f178c5044ebd9f1a3e5a4a3c569128d2a3e2f485c894b72a3c2624a1b8aea1734336866f00152696209838b07123e3a369c4110b991b461c0832a8d67091c35040c78da21b3c36980c7134a21fc47e892914b61acc25f8f7f14362262359c9a50d9e1b4449486b3183a22640638ebc9f2b04c40b54b1b8bc62c6a75ec87f14370b9475e46b38d9e031c4d28a5b1f2a1b4449481bd05761acc7cb8a1b199e17143f585691369286e367887f122e137450d88989f2b1b3c4d28a5b0d663e5c36889290da623f4063887f04f617342e585730b9e1fac06882cb05a23e527ccc5cf1f2a21fa7cbc15908fe09545bac009001a1faa359ca5b0d9e1b444d289290da623f40e185750d663dfc60e84bf1f1a1732359c6cf0da2269449485750386296c36988fd04f622647bc8f97082612e425f82cf05960564005824d030a061c0cb829d12421acc3538b750b0d3e5e2ba81c30b9a3e3461e81571af13e3623f815904aa002a7bcc5e311d9296e36786d1134a24a436988fd018e3de452d841311da3e347cb88990bc6269436786d112521b4c47e8a5b11da031c43f8f7908263e4452b88da9f2f070c1758f7f031e05545f782471d9d3e3636780c7134a21fc7bc86d311fa1b444948a5b08263e4446d82e311da137c20887eb01a23dfc546889894b73de436786d1134a24a436988fd018e21fc7c98f8d11b60b8c7cb87eb0ae6132426082c50996296c2e44f978d9e1b444d28929166a173c063887f1f1a236c1718f9596fa23b27c6c6d30d9e269447e8f790da224a41c58f8c9637137c58d4f9381a213227c8c38b106e09ec174838917de0b2a7c7c00b14453e3626480d1058a35e47b485cc9ef31b3c36889a512521b4c47e827b1f1a))))) (q (q (q (ReplayFast.packedGroup 6 0xd9c2e78db30b9e0fbc1b3909506aa1454846852320fa118424c81590a7620dc6548de5098a35e475a85cca1370e9c3b686b384aa1aca84cc76b1bd1425e03883aaa12b0d54230908d02b21d2c3a6854120961acc00683fca12722bc46c89271036225a848c6c7178a09fc034508f974633a6006800b001233a2846c3552112422e00883e30e8942261aa908788c20ff2842cb6f0235420e142828700d5420648a84cf11f541fe3b186711bd141f6801891d0d9a24c2822c91d118624ac498862120ad3f6e75e8c0b00121d1275ec06f02a2302c2814ca9a08240aa3a2c5030c7304bc0a8811a86ab0d9c7ed863919521d142c7902106aa0fe481b907d208a339c03587e31d7a1faa83ed0450e9a264430b504589fa0c8c53343559b760d4c1aa831b00ae115430d4ebd8e0a17c483e4ddd85ae291a6e8ce95054d1d1665487450e6a0d4c1aa831d1ba2015a3a2d0451952412483f8639206e148c1b38ddf1bba1404329847f1d7a0c945d187050c3615c442d86d70e89411665490490c721d34822507f995218e412a90459bbe377630c83250a0132a66ee90370c72163c810859d07f632a4822507d801236b40638a16995340dc31c8ddd0b1e40847ed859d07f632a4590874b0e9a185c825821704521a82654d02109fa32a408d80511d62185c3329045874e402c1d54ca9995200226eed07d0c7240dc82490450022002423f8ddca08b3f6c31c90371bbe140408d805300a23ad47694ddd9bba41141fe507d8c7209546ee8ccaa0f72a6446b5077914e0b7443a504580aa3aca665c2551a663aca31ccccb0c72163c8228fc4942f285c3f55067932a3e6427d4ce7801211dc75c4cd39a36132c66980a1094518e666583fb07f2339c31c90670b3a3f6c83b83ab00d241e67a48b7385022dca83bcccb07f618e42ce900b84f6402a594c92b11d2249447c8567165141ae4738893124623dc8358878a0eb24b4839c8af124e357c44b4e9f917e3a7c4415071818e40cc499506f8712173c29d906900122e8c6d684cb1fed339e66583fb1f8a419c81e8639199616742c78fdb19ce15043a6904b1e923ffc15449b3914226cc4444f5f9e920a9a31cd0671996163c31c83a3074e01c46058f5f0e6a14040968d7502353d7e66585f11ebd41b606386e89ebf18e483383a7048e09540388f5ea0d710246124f5fa0963faa31ccccb0b1e3f6c1b383f91f8a0404673874b0c721b1c817826f012a1fec3f18f5f0f29419e0378c0b202d419607b82bd01fd418e49a86d7124d415603883a099cf1b1c27e84fb012a3e62665cfdb06ce40dc6658fc502320c7419187351f3213ec673838307020e1c82a903119b9418680085231b65415680085230a762dd473786db0e7d339e6658fdb1f8a04647cc84fb063a1cd4191903707de173c82a8ce7075240c4034505b912e38460d68e1099cf173c1cc895f001a339a82ac393072e415436383e51ca6337282ad0010a460d9c1f78db30a460d9c29d8dad018e418a7cccc0b07c601aa665d03706ce332c39a8fc50e5e0ccc080903d025a0f046ea811b18b61bcc04a8ddf09f6148c3a58715074e0e8c03882510aa2138c16582d11f321cfc827c6b7018e0c5c4614f999f3224ca808c27b0549348e48e892b11d223e469189249fdf0ba44b94ccba0c2413c817903706ce173c66583ab00e20954128824720b6412c2a886a10a461dac808849d0972138c82a86c50b9a3fba808d03720c9332e830904f205e40dc7ed83670b9e0e24824852320221274833855108fe11c47ff8db30bee1dac3508269077a332a833c53b1f2128360638a0ca023148c817906720d240444e3c76b138d4046629902f202141a629d800d001233f2833c5230b9e17ac6d9853b14462fbc26250659f8a40f42515061a06e413c1d3905b048e09540389060a0c7400c8155061a0961544350876d183240f47e2505f917a234482eca991241416e0388c0b09f541661f08414a0af1b9c65a88d6a0ab412c3508fff07820a8a829c92d0caa249a828d04b0d421bcc3b6504f9fb60fbc2e78fc502a241242a0874d0e96412c359800d0012339e5d187cf0f4e18843668ce6a09b0c0c151504b88b61232824cddf09f5411e67e8cdca08b0c8c3634ce98f9e1e9c3108ce8955709ec5554db3a06a36ca821ce510e691c5638a87110e1a230238ac8c70e2a24ba81ac0c7206a24ca820c0c7124a1b5c499503d811e403a81ac6d911f140c61f286c6a05f340c4628715125940b6029805506c93f6e7ed9037001640bc8169031206940b62b7859d205940d68178fdb206e002c7e2831d048e095481e9034a07f407c45886df125140f6009903d0d42116c1fe503d8dea333281ad02f1fb640dc00583991f8a0c7439a9001181613ec291828900260ff422d9034a0771cfc499502f9fb640dc005902f0b3a20dc005824d0ade09fc0c250398972105281bc15902a213f27f7d01d018e1cfc48b8fef09ba21fa81ac24704aa0d9c2e786a10eda0f047fe8389196e3fbc39f9033818e1b6c456502fa05e40c62bc9020a05f01b4009800f1f8a046c02983fca05b0a24128820f030940ae800873f19dd40a679d86e8a04f246457f891a99df33bc49a50019fbe4002812c899008e236a811ccd90e222312810c255049a185a800d0011269407e36b86db115140767fc8932a02f) (q (ReplayFast.packedGroup 6 0x285e8388cdf142e3d5a3dfc4410f7d285e81187950fee0de450b41438882050a88cc8531da22a645ba511784f60bac150409592f2025288ac90f14d22382889c8f50f1221da873c78910f1025604a854321cd43d6004810f21ea015a6eec6650ea9025604a87cb0b1e19944b082110be6179415c86c70ea21d8c5e782810fc61fbc3cf87a90ff61fdc3648ddc992704b464940958f963f1481e84a30b1e0ae4878853d09d217cc01d85e5207a1b1c5fa809502522f3c7e680f5222609fc3f1511385a209fc3d487ef0f3e44463648a46a21f1024707510d916e228446583691365442e44f8b5911514426028810f00d2085a883c3d507b20c246354cd39816334c2a08754a20b230c44a892511ae206c456510384e222b2880c08d005d43fe1888972a1fb0bf415250fb8c2a093c30d50f9917e2b8c45450f7831a061287ac67b040e185a08ac11500cd3e8e1438fa2a1e719fc0dd85cca1e31d5c66984faa1df066415041f1854607c4153509b84fe265a828d0491f8a40ac2514cd388f2302a595c22d054d1f2e15c85cf0f9614544bc90ef213617b40298455218e410428090eb1b7a27c42918cf101222fd46ea90df0996334c8128b2b11861b2c45e502592421b2c4994cd399a62cac37388c299a71b9c4994b9991660dc444d47cba10e41443e5907d204a0ae42e790ef2136014c02a8455218e14042918cf10122003c7698b9919a6230c4568ae3126508462bc82110c2d414684387cb204a43bc84d805300aa1154863850121d636f4678800f1e26186410b84a300e2098482850e3821604548718056a1df43a48124b0591b6232c4679023160943b626286c701a215e401750eb89f640ac28050e99bbe17e43318b5c8f97421c3e550e78572008a871cd8900cd1f2e15c902521c619946ef83fd218e17e430a85010f96014c02a853d0d8a40f476584a30ec613a4816904ca1cb23ec4938b5911d5438e2b88e4f1bbe336a870c8f7122242fc508508585920b1c01781bf17dd40ae0a9903ca04b40ac28a90490a46421438a82b91bbe0ff4280805313e233c462d808f012a437c81285ed16dd40968388c5920e224848128932a1bf437c2fc82eb0c72079416650df8d8e16ec16750dd923a24ac56b8930a1b7230c57188aca1b341f4374502ba18e421415c902aa17b316c280502b8a4641f41f785cf1bbe0ff4865805308c23b6c6788c5b02a6023c04a902b0bda410486b853b216e3e8485e502b801e01542e781a121b240ac4da82a705fe40b286cc5f9059e16ec5e250d7a032348e8028d22a1ab22d426c88baa05741c4865907d196e435446188ad06f240aa86ad0712009434e4628379115d38e607f89b51c7203ea868c8eb124e29a447d50cf9a3642ea866c91d12562b6449850cba0fa33ba864c8bd06da2342863cddf07fa118427d50c5918a0db446c50c38caa2cba860c8c311ae0db480e50bf91820db446a50bd99a642ee46188ad06f2407285cc2630d41423e2a0854320fa423a85bc009023542564988897115e0b6c84a50b5a0fa40bc61d50b38af6060c005817f0ce61d4434b8256a10b0ae48598ddf07fa014c2308edb0f964212859c66b1bbe0ff43a8875700a6015476d86970a86150408d8bf5001e002410d82571b6716ec3634c3b9b661c8450f8c3a86ab0c0415142b985720d54858c3e517ad42467a19091098942be2f883fca15b0e642a0800ca157227c26c88a4a153083430d509b8be60ff2848c53b17dd3af60ac8ebca113163c363506995fe3f826e8c00b20d10d5615c83552112127c230859d19c1365e29e84c099c309f46e84ca982aa2fba1d5c98706a6365a15cc3551952163c15c90210756004c1dd8b2102b200321d5cce1057232a42c79021179e11cc1d5506596fe22da670c2b91952163c1aa906519c141be3b08a1ca0cb13d43a6861499c30d5415c83bb1e12127c654858f05722f3c810859d0cca185430b8441045a412c1548fff08e60e823a2c2db148d11ce3638cdf0502019a1ddc01108861d1215ccca907f232a42f882b906aa32a423981590b3a11841dd855100e23e6480583a687770ae41aa8515093e32a4239859d08c214ec8258159213641bc83c8cb304fe01a41d542b986aa3c2424c849f0a2e32a423981590b3a163c282874b0a82412c83286ff05720e3c1dd83c30016338215cc6c70572056484883a0a0cb1d343a581590a4617cc6f486b3007638741d0800b001237e46d6885320ca2d443d5506fa0de0e2429d800aa11709fc1408cfc88e70d548458472a12f091c0fb508d827204ec1534f9980de425a31cc2eb202111ce2398355093e32a42ce858f08c22f3c1d19079196618e413f8f98a0ff22dc05c88689fb709543a7447386aa32a42c7908d1fb6412c23986950e9d3f6e784851721520e3c83f8fdaa1533af41d080711816140c853cbc5023542361ce908ca14b2fd428150a384f60a9a850c2ed202142367ed90830d8d3e667cc850299530d54654908d02b213d46659089129a11fc0064fef84f63fba84fc15502a2019c1438096a12b249c4988a47112d36ce45e89fd11a132a61aa8f09212a42340ac8ca91b661544038847108fe42641d3509d9e920a8a6d9d08d0a7605641aa84611bca126465484c517de095482590951e12426475a86c705860e8a654d08d0a4642541aa8515205e) (ReplayFast.packedGroup 6 0x3f648034ba9975241f42e790cd05a2031c86c4fd99fb21cea8b0ce95065142c685881e8a2bf22b41b888d6a2bb06e412b493f927e0b5c16d8884a2b7134c4655159801a09b48a951578d4209142e65155838e31c28a9c47108fe1a828a8c8d514e622aa8a7cdbd0f7e43ec006514d9fca24825fdc75f1841260e3af898289f31b1427c8bfa83eb0a240fa51498a860a2c08c8e3b19cd442644886551125435e86b90caa1fb406480250df96ca24aa85cc6730ec642e2859c4fb09fa11540888056a0e722ac1b888d4a04f17b48744d7785161b1a638c47b08fe173251bc92911da23f44588e1510fd285e469837111511f2e88588a083eb085419841e9812a0ae413e81e908c2127c7848e9518e233820f4c09504fa0ae42e781e903ea1f2c24e84e10de61be46ef83fd218e0a943638eb91b7a01540bc81a10f6201a43d3806b002a33742f7885b0dba1d442048653146d1f2e0f485eb09460294757809503d207d413e82b91bbe0ff48638edb0f96285c6bb8cdc942f14ec20b8a1710c613126bbc1e907de025452581f51d5e0ae425190c71bbe1f2c56f85f7014a173c5b789ff200e2f5c0bc8caf1a4e35dc56b90729aef239c488887909b641aa693c8a711a20dc481347cb8a4636f425180a51d5e09f488485410d8e285c3e587b10fe61ea43d580150fee136c2048b0e8f972b7c85941e9812a292c13e82b907de07a4265849d0f96377c1fe90c71d7201546bb898f15b600bc03487e30432437c19483451a4d3fae13e83451ff935de265827d0b9e17e47f58d77031e1fbc5c987a69aef17e483e85cf054a43f431c87af05a213a429e904121961ba46bb4feba0fa132c56f90150fdd33a6468862111a91f2e2ce858587f633820f4c09514960fbc2e784a3014a07a40fa907d1bbe36f42f690e917ae15d403487e300d633a20fac27d211107a625180a5015a3abc04a8a4b0572452483e8585012a173c1f782b914963abc25180ad014a45248a6845509f63b6c63580390bf236f422d827d031e06cc56f895f0a7611fc8658b6f03d21e3c15081f51fd507a62e7907d208217e41a2829b1fd607a416690290f95453683e827d1d2a015c19482090b0b1fbc3d387f30f5616143d4514984fa173c2c7859d07f6344c74b8e9505a20ca410487ef0f622df43d541b384fa063c005820f03660984194829b03ed407681a90049ff323d444488f71a0e22826bbc8d71ff20dc44564a1793fe0bbc50b90848f9722b446b8371203916ce3e588ba812b02542f585b296df285c06b45b3812a35dc2d990af1bbe014c02a8461228e138427d85011b7a33c42a8800f16de01c4333914899c701c4671514b84e244da870cc5320ca438467b86551fc1452610b8618a28f43ac251514598ae31628a1c1c5058d45068808e9ca27f229c1bc9026a27b41d449a513ba1d63f14605913980de40f289bc2d9131916de2918cf68b67025415c91390bce377c1fe805308c216cc87586c7094616dc89b5139857202546bb8ddf07fa431c02984611db6150c2a090eb19e242dc2518b6f0cf644de3798750a26b205c4575133911e234440d88a69d8b09ec17790110d8e05e44b94d778be202523e5cd77111916ce2808dbd17e9025604a85150f9617942d99041012a126423087cb0b3a163c2e785f3093e3b144618925112a422c46b8bcf2243205c456508ba0f23d7c13f87ee9d8b3b1489086c921162f7644b891511d62f7446c5121a2423b12845d08b1ebd4486820908b1e2a0a92537c7110a5a29ba6dbccd90e4116ce15c809509321f2c8848fed1e12163c2e78db7118623a449288f9081217cc44a9133115a06b440b88d72242194c2d9513380461b1c60a8285050e01a26dbc2b9012a12643e591091fda40642c785cf0be636dc37351218ec637a43aa8471209536de5e78db6a213365c636847d082d42ee4fe88d69a372cbc46b40958f960254239c73507f6384a04ac0950f96173c23985e50be64424890912f224241d436490bb1f6632dc68d51318e8a22c2897c92b225722544928d5f1159442604a87cb08e616742f283fb2082173c805912b2212230c49589252186235a884c5cf012a1f2c2f285f3221216741fd900b20823ecc65b86e70de21b2446c82e1112d44b6460892d12222354449840b10f144ae8209129926623b488e8b6996d2245a884c0950f961794239859d0b9e0fec8058ec5218224ca762d0192082442437386ad0d92245449388fb11d614b47625109a03244227ecc73f1fb242fa893c83317de0b327ecc6551fb14496261912388f6105a890c93311da447448b84d91a350f2e15283cb054d03be7a480eea19f024401750bba032442485d8db72032433c8844d919b22231a884d041126644743734fd9917e0db44694a1782ae285a789cfd9126536de36486f1112e0b6c4574a17829e13fa239c0950f9616742c785e50be60fec3df912108e6448c6db86170422442427e86c720f2285a6dbc6691e2639bc005885b16ea2e8c6d787ef05b636da891c4730f96163c3df80950bca4104825912288e71f2c2c78472a2431f2c2c787bf07f602542f290410b3a4484825900b2247448c3b6911ea21344246898207216d448e329866910a63b445978b74a2431f2c2c78fa30d8d447e7e08616a23b24cc3648934a0cb2c1459788c520ca22ea88dc12917e9))) (q (ReplayFast.packedGroup 6 0x3c2427e5107804614f436287e90046441c27b84f51db63a528b4cf090fd1443e88788f899cf339c4ca4951845a2e8c7378dad10a61b244a84c299852257a8b0c5410361441e883832aa2af23ac20488faa25710f4281512989161a82883c4f700450eae1d5872ea1d30e541c9800a85730ae486dc515149525d61448974a1b3145439a4baf85162eba85fd02102b2414285dcf09094d2c1613e8119160a2652858c4fd09f6044421b8056a133046480389949e9f0bfc7a75051801236b215ccb9f05713a3e7848f469c4f0a0c7474b698cd2389a594ca8309912bc60068bef0fb9291e22086670c290ae615c88ed0b9e4474499904116d10ae615c90410b9e291c5788b289fe70e0c8284af18a46410449d8af11d9a249a578c6e70d5a1b247f94a478be6410404a85cf04fa315465b9099124a22544958b19035a22b45238119014a2bc284ccc551ff71b9c37886c9112e0b9443e42b9a082173c89480950b9e0ae482f87e91e12067c2d38ffb1e011fa625087e9094d3fee2898f09033e169c74b856d0ade0b443ff87e29bcb19843c342b9812a417c7fd84fd09f6129c15c8de4a0bf09f40078119132a02945828513203b067c6704ffb84fa144c7848e95033e0a9c2d3849b20390ae604a8c55196e173c15c85f31ff5409e2898ce0a03b050c26142b997fe15b42b782b9168f3e4c5a350079c0e3c226f2cf010b4e067c0cb801f086e1fba6dbc403034d30a621e806a975310f40064b4782861322582c50308ae3a54529cba1065e093410c4a479e021b1a4f1c2e1148d0ae65418a530065050e2b6856f005d02560f485eb0572050c01180948253003408b8502812b04a428a81e9028604a415c905f2162025481384611bca0f8c281812f18b6004408d89e3028e0fbc2e79019203a3d245d44a3799ea36424a6c88911ea23dc45081ad18691a0685d88c2845b031c49286df115907a60a182b9004607a40a1812908c217c46f28f43215e00446ef85151e12127c28b82b907de173c281822d20021a2c62d811b00de01b482586812132401a345cce104fa08ac8b0422d83d217c46ef81430a0604a42308de51e86314c2fb803b1d6a42bc28a8f09093e145c24c8505057225344b690fb2152336c32986670d1608b40068c5b028e2d1c07b8a211b6e2c143568c290d9a3f5c51b4db7a1b224d2582cc531b6e419485f8b04a19b19944a641e9857207a40a180229a47159c2d841e9825212640a1846103d2417c6f284c099df239c26c89108dd3188446844c7806600bc26341e98252145482f907d20823c2424f850507de173c69181e90bf2406467783e507c641f4820896d215208b4115863905520b4418186e920523c4a85fc339118d1ba682091570dd1348e094851520be41f48208f0902860ae41f785cf03d20f8c1f285030bf2406485f8cef9a4633ba85fc26912da336c1169106a0bf0fe40f44d9784d20d1c11e4d31845a186a668c817116130a6366905e968f0f6437a83d28287365c0948461057217c42fb90af0076004424c8517093e30a40a1853f1a623b145a280d51c3a2d1a614c75f2199050e0948d970be2118428a8f09093e126485780110bee17ac27b82b907de173c0a191651d8a33445a290be828704a46cb85f108c21454784849f0bee3ad485785eb09ea0ae44a6896d0286336c329868b041a08b41158551029a0f6476282a905a243644948899118e364461488b0a1b3314c83250cb916a221c472889f102e2322855c8bb13fa233a830c92b225624ca822c0f70621365e8b481290a2a3c2424f849903d20fe487483e507c2148c23083ef208a365c5e785cf219641f486d907121b20b4437390610bda423e68e82db2155418681785f903320aa47a48fd8a08b43a4094851522d207a41fc851707ca118428282b907de173c80c90450a82423c82590b90d8e09ec7e9902f20fa173c3738c3b126141161fc83e507c2004c1f785cf208a41842f68f491752053468a85511ffa01c423f827b1c6945a615c812922cf13dc784916584fa381a8b1c9311256456650f891ca1d307a409484f507ca43ec0a1800d0a8614544b68f09045608a4116820d21220fe483e849f206a053429185050572173c66d90e907b20aa416886e90c72455a374c6e91261455e66c9157118e27f446d5157a06a3162870c20d1e1104a60f483e3025213ea86bc4e71d5d424629d853f001933c6270909095f70ca412183d4825304a457d8cf0a0a3098c1ec4cf1857207a400883e302520f948a790b119e217ac2f883ef0b9e414427384e10de6335485f90cd8a82150c3a88673001942fe8179007a00e27fc8705051825207a41f183e5229e42c42f8905099e31dac8a386f90a02324c678412983d20f8c09484faa03b41f480e88c3126224ac48e88d72087188465a412983d20f8c00890b1025214046de9042a0c30fbc865907d20c243248628ad9217d411682083ef21ad04a68668541209607a41f18dbd001a14f400983e5229e42c4008850119e2014410d812921d60f8415c90b907f219cc822826104ae07ac0f681b91f9a03d47ad5045a03241f42e785f90b9a07147e990451fa62a5e80c907d152d43361f782b903d242c41f18dbd07ca453c28080111ca233c409483f9175201441f090cd0bda1db48ac80710cde412c8ab50cda05e148c1f785cf2082) (q (ReplayFast.packedGroup 6 0x4b47e14939a22a23c241dc00d1bf1087e64486691a6503be820821f10762494495893901dd25965ab8d7681df03bc4f88515043e20ec626868f21b6430249cc52316a920ee15c821f01de410441d8523127224645aa891a9273148c49c871513e23f6249cc6cb0b9e145473f868f179920ee10f80ef0572410428a883b1fea24e445e89f1165e234249cce7f0d1e292a41dc0ef0b9e0ae428a86cb208213ec6ef8964843f03bc820883b1312087c56f8633012a24e46778c010d2a1cba677c63312723c8256fc8c31532362a4c4c83b01de0ae4820821f19de262445e89f1153223424c4c633012a24e44c4805300aa10ec6008eb915be1a243d385771fa124e64c384f509ee24e2677c5cf0a2a1b2c3198bcd812a259249cc353041a42a4362832e843f087c077483b81de148c10fc633012a145427e84fb0e6a2d3439784a708761a1c00f90e306a640f2093c8dd0a5a2382077d04101de049c10f919312611e5e5e688e6843f049c07785cf20820ae48cc85cf20820ae4800873b0caa33bc802412781de0ae48c390410b9e24e4492891d11d224c441d88c31b4a23e480c84090e0a1cfc54c8ae306ce235c4568de50969017e2828f09043e10243828a410e761cfc57181270cc2017c3cb84870ab236a40af8d489b4b24e441d88c3230e410407789310572247483e8ff11b4936b676190910cce19a481b8daca123129c76180ad21d6322457e843b0882460c3f78579217d369648988e90e0a24945208859103a1f7c39f8a9915c60d9c46b88ad05e2369465b8487036529161428a449fe3230c38285051e12145c4fe88d70c6e1cec39f8ae30ca60d9c4568d8905e22d8c3f785770886342241dc93912621c1407782b920821cec39f865306ce3e6c08c828b231e42647038ce31e12339c8bf8157107613a42504f9b9a523e6c3f786371912110c7848e0a92730ae482085cf233a0ae482085cf127243f26f2c58b015e068c00e4939a082424481180ef0e761cfc1b386531fe20ae48c385cf200a136486a8cb715322b8c46788a50612379449c8da50d8a1c9a848cff1057241042e791971fe203bc15c90410b9e1c1439d873f0ca60d9c8028d2909b2406484c87f30aee110c30e881f0426424474751a580fa01dc4208409084d45fe0f48ddf1c1632227f8c2b920fa4104472856316c1379680c8d61196d2e1e181887a83670cec8bf40efa30e173c8d28de51256249432a89310e0a410407788c3165e235c17e8b190e7a252c0d18367115a09ec16340ef924a1954498870511d2148c8208b870e7a23e41b3918f01de3c248b590b1216613ec25381170fde315400f8039086606ca077c27d00aa0d340cc80ef222e457a6f2c523057237947848b4d09f6431c7f84de5a34a461c29191af118624c415c891d124a41f4820821f122637948d8c50f0c5625da6f2c859103a1f7c6f251af847a3a3a8d6c653165d08f631b823c9bcb1c14298853304ba45fc3be8de50e79462e8c58502a34b0ae483e90410b9e469447186e709b224328d2d1a5057241f482082b9181e2d865b085cf234346843734c79869a066413e82a0867718b419d8c78a35701ac22351a5a34a322431b852305723c248b584fb025646a66ef84a6a34f15e452391a7001537d600985771be9469e3348210a32f465c48a4afd8aee110c1f68afd1a11469615c80952082173c8d1d0052343132c4a08cb6a33f15dc221881ea33b238c8cb890ca33710ec56f519991ca243c8cbc4d9200946562bb8443148e2da4094423d869a099c10681990479464e492892b0caa33b28c8c1171c0e45aa7cdcd290fde15dc7cd509982320a2c84c89fb066214fc10980089a5315e41448d28a31f0a2c84c518d872a0e4c828518b95be04643f7518993fa230a8c3c2b90bf145e613e8e9522f1461603c807b076d460e27e8b4d201f3b0c25390e3201d262678f89889b5f00246d751819c261cd28bfc25d1a9145e61958329022245e26fdc7111bf545f6316833f18f145ee38285310a66254c3ba851106821c820d5c1ab0cc226aa8bcc20d00ad3cf601580290b61300621d846684b7096c6004b618b9e0fbc5b081e88aff08ac2bf4dbb9f220b2268ecf3d205a445a2cdc2e105c6219215cc59b06ba0ae449985f31132236c17085cf11da282448b42b98b3645cc32182b91a3a15ac2d3819f032e261c7698dbb0876384a68ec59b0c860ae41ae85f322e6173c8bd91790a2a1cd4253829b1a3945e682091791d3d45ee28a8735094e384c14f80a521d610dc2d3856f0f5145e6591865522ef224c455881711a945061b68afe8187030c017513184f6169c152856d0ade4502897c0a7055141d609785029273132c6b28cb68b3745cc49c86310ad6169c0cf859b032e3b4c7f8c43b1a36015a78ac56b179d37861bc82db1bc1346e05690ba927317cc82089391266447468d85f30b9e3c5468e4d1b9252226488e9131126524e62cd85f30b9e24e4493892d20ea347417490c515fd24e62cd85f322e641042e789391fe2230c492892b0caa34741748d1a9fe317cc2e787ff05a2347613d8bcf0ada15bc2c891411f7124e68978ff10ffe348449c82db1a3924e662a8938a2eb220c16d889aa2e716640f4459b8572166c3229171a2e22922368c2830da145c60568ce0a2df3c24712515fa2be24ca8b6c11122d7) (ReplayFast.packedGroup 6 0x231444b913511b129a653490ca989b145462650fd835e162a771c4fb1dc6140a87ac38f0722414286dc64f032a169a84ec479088d420e488816310f141d60ce8638a0ab01bc82a4efb873a1d5a21ec06f002210f408d85029d83066488b4dad845625b25b4c21121ea01a24c0d1970ea5254645e833911a11a5e0a5815501f90eae17e909c845b10ec4c041e9871e0e445d140ef83d203bc1d581e916d203be0f4895111d22494077822d0a7a23e42048c150ce63fb42a185410be622548b986971c5624ac2b390831b5a1d4234bc76311ae1d2c34b88e90a7a23e42048c150ce6230c2f988950b9e41d44958567102e22b47608257179e1b142b785911e02086c0528b2a92ff436c492422d81de403c4a8892501de07a48b9897f1256159c47485f3112a3bec87e822d115a441c8c9910ea20f25440778efb21fa22b4116892503d2230c2f988950ec6205c46b50fda1fa008c1cf9050a1fb0e7401150db845a448277dc0ef1df64582841ce0f11593bee077867100e201bc4a88931124a07a48b988c30be622543b188d71df63fb4890806f00462b7c28b90db0d8e420c5fa912aa1b7164478080a5094a42842744efb91ae244c4618c6d06ce0e846b3887b1d970b7c6da497f8ad619943188bdd0b4e31b482b495183d225fc76583ab81de150c2a090db17ae03bc1d591730b9e1b148838c211df6254286dc0ef22e61d2c8838bd68757190c1d54ecb83d22da44bf4951870e00244a84b6981de3bcc5b483ab8eb60eaa5b4c0ef16d2436c8b985cf17ae441c765905f070e0e641cd89509de7191c8b68a489d9703bc5b4856d0ade417c0354b698ad619943188617041a3a3a523c56b148d25fe077900f01de25fc0f485f322e6173c5b44e2b8ad619943188ecb22fe185c108911f1bd242e410b4b698a7a150c2a080c720ea2da4493892d112e23ac5d188fb0ace10243398e2b09223bca83ac53d0ad6199439387e89c5724ec44b8aa911b12da629e898792763fda4bfc1e922e603bc5b486430eb62ca44bc897f12aa261c28c851b046608dc24685a70d4215b43398023163e111c7154b6981de2da40115057833e45a278ec4570a052f763328631152d2da60778b692326031c0f485f322e62b7c49d851714922f747668927125a225c47588fb0812159c8cc8ef39c1e22ba766c0c70b9e3b325eec665152d2da6077876303d217cc2e78b6917b93a0613d8ef296d307a48b980c70b9e1b248d04adf89fa129c0a8903c952f15ac810861713f728a42d341e981de27ec0f4875b1e3a261c3258e8083d32a5c07789fb20ae30545b483990a7a09f483a81e908c6194474a8ade96d32da43478c2096d3084c339839916d243f430c4f9b982a19cc1cc8f9b2292453e1459006a0af03bc82b8022a0eb2a5c4958931123a35543f45057952e03bc4fd83990736414482b916095fb110457e907512c13c862208f20a0af03bc54b89fb1262415c48e42b9869a0ae282bc399073641443479057125635544ca84fd09f630a4088831d08660ae402b5057888246548c549fb81de27ec807c75b13112ca63ad914e93f72a5c07789fb0ec62ca40118c151a1b19cc3a84b29952e27ec0778391071e41443b1916095fb322452349fb952e03bc57e822d1fda14f40119193118624c446b8339123a17e4686853d073e0e74828868f012a1a1c34a8b29088227ec7848619207a08ac31c4afd952e230c49888d7067224741d88afc9b5b0e7c1ce916120a12bf654b88c301de24ac3328afd229e1d4454b80ef182a15048c98665126241f42e78247049a367480c8bb78c3e415a57ec0ef152e24ac3328925123a2bf429e874b182a23e434b85cf11d210242c581a304ae081c78491a295fb03bc54b892b176e2a5c49888d7122624ac34780ef15fa025434a8665165217e449583bb1e1236243f7809503320a0405287af180313a42524b29a22a300480784fc95fb02540778665152e230c492891d0ac6173c63683671652469c68d8dad18aa2bf4784887b0fde36d45e28281014a0b447dc819912e5468e34780950fd13d461418efb872e3d4477d519d801600343d350db872e008a803c4f7200d42de2538973054a064c784401791b2245445788fb002e21f254bd0db13122a5a58fd0b7001a2c7a8ccd1612331466e1ce8750a3331d3c01191978ce60e7c5d14a9781de436c54b91938a7a43048b080230ce62bc4594c53d02aa05445948502a1b7436c077518f811a035a86dc75b0d1e436a8c3c3991a5201a2824d049230713f481e84a6952f031c54b4795801200343ca517fa29e15042464ecb80a60154765514f8cca1d3a88ac5770886453a87ec4f90045436e06385cf012a468a68dc0511a351e563ca87e2a1ab0c0c07f81f30551430629e874e9d973b2c02b50bf8722150c3aa47958f2a27f43fd509991e223ec45b8db511954246062802e9d9710ec7654ff1823201aa7e1c63f0e693d2e13d8d6510ae358429d853f106d3c8640f8e8e9cff3bb47844df9922a137443e4de58af206126d4c13102660a8a6d2c86910d627f443e4d9d8d42367430c4d8b9f8a3b0a699c7690e6e0f740b48a3a99df18d48cd4b618e661a3c39a42b98412064c7a540ef857203bc49089290ac64094499904116c12f3612186a096ab09341954adf840a0ca24c4c51515aa34fc3978a3b17d6)))) (q (q (ReplayFast.packedGroup 6 0x471678a879694df23645378896a38746ec8e0cbef106626da8dfd06511f530de61b869ca35f46bc8dc4bad871e2eb28dec38f237146ee1ce91b98ebe34328dbcb5911c146d6004800d00161ec28d9c56b235f18c481051a184661a828cec69d186e1a8a0d9c6cd036516362c7858c9f4b0e747d2498582b22612775c3591dd506ae36b81aa9547031c5514fb186063ec273ec2871cf93aae1a78eaaa19719d486085711c9e28b43a785471096093430e902108b220dc74d85cca09f1ac482750658dba432a715ca471c55340e39c90649877340c61d4a5f833a297a2c6c5690b1933961748ce49ff7031c7fd4afb87062bea814c27d14a53e9e06390289f4b19fc7d24d2d97de34b24c2c06d1f4d182e30589849dff015477f4b678a8a2d9a775c0511dd5381613e8e0495fb150457e43f584aa0fd219dc6cd067545f6366917c835717540d54d9780aa365a345c0550d1544ee24f913aa00b031c80245af8ace16ba7cbcf9701f1383e36f8e0e9dbf004c76f49d18a7a274235cc4d10d7118f6189863c9b1f07146c74771818e1dc27a5c2ed1e95087e028821ea30f19ec8c343bb87762d32856c15921593fa613f8fe897b7031c5ed4b398aea2ce2687c56f1a1d2eae2668baa9aa71b6c6a94eab84f63aaa024c0c70091011e06380469b1b07146c64d0b8af2342a376c0c70dd91bae06386ea946f0c4c51b50db8ade436a8ccc51509412aae1748aaaa07311ec81c4f7184fe3dc274cc0711d311bbe2b486eea0471ce4811511b828e446a72ac3e31ca9125e11d8496877301e403d83b8948f18c45235113a22622a28cbc8fd118e21fc46d8e21116146563528ca10919462e49388eb227a176c44b44c791b6245c43f8d911b6905de261856b0c621b1c2d1809302ee131a8bfc19d222d3a4e0cb8e92a2ef14b45b25173861a1bf289fc8eb227e22ba8b6c19d060a452e7499149840207f413081cca27f385443e5137a1f628a430d5135a0aa1d5a898c6c702ee168a890ce2110e5441e3af875302561bf44c9867114fa054475e84fd0a06115c223856d0d8e0a3c2d250f985de1bf2868ce15116138861b482711c41427611b8056a10b231c462889b117618344594d07921a245c44689111a0e22924d4c5db111d04ae07780031352145437984a309fa128409580950c7e44ea835c011213a140a824c4090a5a2ba2806d037209129a612881cc929b29a44a6454d8ade1532776c19f1f723bb42d34fe580ce01ac0348b1e8b1b16442c6913099eb09ec363843d07d63e7c77189fe94df206c457498da20225ca40bc23104660a9a1fac39f16f22fbc4db41278012467202fc7611559000e07785f10bee0fd453e80031252017c7f0879721f1000e1fa80ef14fa17dc2f885cf000623b402f88fd08121e5c585400387ea03bc2fb85f10006231402f88fb122a1e5c54588ae80070fd40778a7d00be000c81185f70be2049c45b88bb0a5a1e5c36b8c58824f1b5c01d87971c72263440b88c9024e2a624c6c8f11112232c205886e902f33d440b8881110a21941388cc91319205e67a86d7102e13547f29137113a29bc4524e3981560c1c2738e38800703bc1fa805f0bee17c43b58003117a223c47987970f42229c43a8e3386f2452a6fbd00d0b15000e07783f500be17dc2f8800311c222d446e87971516227a02fc4e119a1000e2b180ef07ea1b5c2fb85f1000622dc20488830f2e383c44d400381de1dac1fa85f70be20c043cb87a11bee26d4001888115162232001c4090ac61b5c71984d51c1e1b5c3de88310fea2294296805f169a13f482484fb0fee31ac0a8843b04fe000c1eb4fe58d8209c4452852d221538ce4398a8b10cd205e435881710cd37de44488a11c6621ba672c27b1f224212668d12109851e5e1778796967f0b6450c479799be09ec76286c71d3a15dc88043f581de17c41fa876b208603bc1fa876b220e1e5c462893520c6414c59788d88f2f0fd4347809501de1dac37991070be2128428287971242287c4974797a05e45243668c3a87eb441c07785f1205e17dc2e783f5117e224448c890f1252239449387971fc243e4366879711ea133442888150fae351443b8037080a121c8b6479789c21bfc168830114ea234c6dc887687eb441c07785f1181e173c1fa8935125a418c82990d1126a3d0c1ff8b0887eb441c07785f1181e17dc2e783f50f2e23f448b88c711da22646688d4505de09ec43f89b5167e236c53b82df227e36d2668c40916152cfe6a2827b14ee068c4db8b3f1bed1e5e463889909c2288481f8b451442334446d43f58b9e03bc2f885f7220e3f9481786d7226a1e5c67288c10fb6206442a88f7122213342968a4100be435c47b84cd10aa20643ed86cd20d60fd48b6c1b3142133962e780ef205e17dc89a8ce50f2f1b5c093879699cb173c07785f10bee441c7f291350caa1b5c8b48ce5129945a613d8b1915fe44fe0d183671bed44d636b84e11e860ffc5848a21168a44d27f2c921117a44fc51084e11fc9452648d90c915fd38ce1bc8e32a26b45dc460512b80220352890c4c115063b8a88fc8fd0caa23da887c8e70caa23b27facff51241441e07785f70be2173c3af8753232645843a786530ce61a0c04a8adf0a26145c58f839f07223f5482191071299410e45f89191246249c46986cd2085441e6078a68a197) (q (ReplayFast.packedGroup 6 0xfd6177874d17e61d348e183f51bbe378c24c8fc509f636f44af884f0bd6416437e8b790e96351a1fac74d23863dbc67a83f50a82150c2f586fd0e961d1c89381c51922450a3e2c39d1e4d0fd61fa87c499eb1d3438084a519ea47cc2a0854319aa4822925c285132d2ea65d48c6687eb1d3437992710ea60fd43a74cf58e9a1c0454d84a523e609ec67a899723f147ce1438d75011a16ec1654f6f872e2ffc141857505923dbc42791e2a387089c3a64ba99752492c8d55193909e0b3a890c283200d441e2a0854300191d363af874c9fe30f848634f058a8219e42208f210a0615dc7f8413182da04c478250eb8ac6383a873c0a1094939fe2738eaf01560c1c73f84e7060e250404a8700a087229489088ba9d971b344794e2b807245b24a6cddf1d9618623a6cdf10e9a29f42a1894d22c238ac5fd91f3172246d442d8daf04fa1b1c2b08e109c571d3453e85431c561e5c3a68a7d0a8638ac332875122c239ec875824d048e36746448d1b1d97377c2c9861c8e9b45843a64951860a31e23a6c94d1d4e1d324a6d19316b51d364c489511cf61d341558ea3129a47645c8494d929a1d4c2a191c2929b0d9c1cf88531cc220ec5d18ed11d9636ba3a6c9510e9a47645c891f310b60034004800b236a1f3c2b38e111be236ba3a6cdf11cf62544875894d0e9a1d4c291854310b63b4487392748e9b0e843a69106929b39ec4a890eb0ca626247ea8c0f13522534821527590b646d47c38e6f1c2236ba875c9930ea2150c1d0495192a23a9e2738a7492a339ec4c48c21237619cc86091b9048e46742fb85f1181e46fc81792750d8e49dc4a890eb0c3e49e493d86cd1d4d49ee43a88a7117a3884479527990ee23d445f8e2111513a9e7538cb5116d3a9e38f8cb51d4e220c70888b4a1d746743508095091a129c22990ea92a326248df902f12a149de46988cb11922214708889ca4eb26242fb85f1237e40bc5ab927324ea25462828513091a1acc30f8c3b0e461b344a852758942129c87586f907d601a4223902d199946fe8df8926a4e7164c04a52718a8228aa937ce1108121af46244e7b9cf61d848b091bd18d2002c6d78bef001a00248da803319e20054933885b137e17c43d38d390ac649ba69cc38d05ea34e2933c5eb24cd49be2048e0f0fed39ee3b085431ce519de33b8e7aa4db10545bc4c5d837a0be45c78c5ca4d748fc1f38b78a4d319dc30e443d8a0613ec097843ca4cf19ac78641c18026002c20a867f0381499620a85caa4c736a40b64dff873237fa930c67d081e171292fc4970d3d49761d491e2a4b701b4033828b23c549664d3800aa4af15fc197525591b20dc4457525388f611fc2e251e3a3c60cc2928c249048a171a927c24b049e171a926c20d0c6e185a5d9c11917662652925c47908ea2ce278ec209065d2ece78e8bb2a4932de441b899f0b8d491e01880330b914916006800b2445490e2b9857524454906038806f175213ea5bcc5c916f2171291fc47908ea171223ec5c708fa1722919cbe72465443e88788e4a4672fbc9194be785f22f9a91ec22f175d2ace2b6856f00d126a655989a911c548ee47988e31232229c708888e935326a448c5239909e0cc2374cd1f20e60dc4374523784da08a41198328a46b26541078205216201a2919c28305f22c3441b82c8a46300e4100522f8b4a08e42d0513f91f644fc493522d80da01bc8e9522b833e0a9a914c56d179d0f6e131838907b5489e129861c8eff1f6c40c88550efd48963e98811109a1dfa911c033005e13228fdc0cb05f647ec6b05221874e449a90fc261037207fa90ec1ad1109131e26388c694df29bc462521b8bee482a5aacb55065d4866352869b049209b290bc0d317dd485613081fe9b7f0a246df5213a422285c39f52038982130c5419202a4232d948a8520f94921682906c3071501482e1878a80a2db17d48b65209936e20dc4ff4cbd8a0632f427e520782c60b7c902c03701d547368e689189ba314ec29f8dd097cf0a0c1c98be6a407218c281520189822a0c27d51ff81962a7a8fec72b1e3e10ec75c51fb906e0b2a8fcc02f00620b2a8fbc371193532b6656857e94671c1451951f59ac61a928f9cbfb0ebe45848ec8f869fcf06747f351f1926a414c8f951698baa45a26f8c75f185d33be13e8579042a47c46f886670016045c1978cef1d293aee39d87051d7547ce493891f126a225c03a88aea3e319a41098df09d77236475d88aea3df15fc0d08237175d47b6028819f135d47ae74a8057022240a28f4c5f5060a3bda8f3c27d1d2a3a5c151819f014e015a8f2c5a7012a168a5c8c833001a2fbc7378e271721478e7038218a3c30a0c1634ebb926a3f8c75d46bf85a606b435f8a7ea3bf225c2ed88eaa3bb239c2ed8892a3b717c46e351d98a86475e1cd8752a3ab0584288855882bf057c2ac4b0d85062c328c3d1870516046471d51d3888604a28c3c67b0426461c2bb91d1888618725eac28305922f5416751cf96ca24b28e6cb651235472e3858711126943d63b191cb22c2305487a8d0ca3971d8c3a9916121e9452e0ce914aa35f25fc44a51339c4221ea6e3c56b1b8d439e3af8c2f0ace158489990e711ee46bc7c350e78ebe17c46038a8509961af42b091cb235e439c45551cb9cde1e2473051338ac644ca8e4ca99119d471e44e878910d5) (ReplayFast.packedGroup 6 0x150c0d7876304d21c9c352910710b600240058a49163a1e9a0d7c11b07ea03bc2a080a10a2612347848517201e14f480c81af0ce6097c8ce869f0e96125c524822f047241f412b90050dd63c4416881b9183e1d3605582a8835f150c2a087ce82ef1504339839919e902860bb900f0a86150429e811b07ea03bc0d790511096028489d8fc507f20fec246874d1492167c087812d0f521fba425c92511d224742e987e907de43723e7c85b236a2e8c3d8c5d71fed06be08d83f501de05dc807853d2032148c0d787e922763f141fc83fb0f621ab436490e48f63150c2a0853d0f62216c7c3880723691ec62a0848d0e9a29242cf810f00d204b43d4c27f054d1d36339869f04be015c0878ab3226201a20d7d00f07ea14f408d907d20321fa41f785bd035e246454e88e2835f06bc58e8922835f2c7447285dd15ad05de2a185410a7a148c08d83f502ee41441cc81af0a860fd42a0817720a2046c077853d12ea028460683f91d7201a2050c4a7094213a405480a114923c042d041af925606bc48e47278ce61d8c131919c835f23a449285d311f210242b388590fbe40647f6827d0f6a100425a85b10cae02bc0d181af059e22b20bbc3f5201e150c2a0853d02ee400c364827d0fd22e8c3638c0d1d722aca0bbc53d02361c9c6068eb902ee0fe44ba80150f62201c3d4417782360fd4077900f0a7a406413e86c702ee3ad42c9867308b61a7c13089a920091c9e29e8ac48dcf099c10082390d3d16f64938b1d123d07062eb8d0082ef150c2a09107001615ea08dc11b0a7a07047de85bd07761c9c37385e517ba12640bb4727823607042b8853d1f7a16f41dd8675218e1c9c28b8f09191236245e292228e4f2b7c7de46e79f7a15c44b084fd15be05442cc92488b7b19d42b8853d1bfe3c844b88d2c8383046c29e81c10ad219ac2f28c6d152a314492442c18932130a0e0c11b0a7a19ac63681c100da31442f687ce8383046c29e81c10cd631b416085131e1243043b187271a5a12342de86e7048e490c34f823904762dca393c53d00e2104c7b78f9317511b9e28985bd0ae616e422389d08b7b31b441b85170a7a173420890a719790b060e0811b0cd631b429e900c8383046c335853d1bfe46444b88d2d0826132426084e310c63b8427e916b0a2647ca094c2d10dd5046e08d86750ae204a40e08fbd0e9e0eec57e84150faa171441b82510bda1a3c0a8839f0c2e45ac10581c68383046c33a857107ea15042a185bd0e4e0b040e0874c858319d42b882c1088610543ea88370496393c3478616858315c49348cdb049a393a08dc12902361b9c42585690d8e19ac3a7875718a2171c3b182c11c69307e79d86ea90971b9c08d884b1fe2431c3358cce909719ac60f85150a260fd4373811b02521d3c3ab876318a2212c71a839d17523c3271ac7571ede38d42b99248909700444258e358eae0e847b7825124c9314603791c2983f046c09484fb1bbe2b7c7c14c018ae615d403346e78bca1b9a2ccc59901291b9e08d812907ea19ac80780230bda1d3c3b1868f012a2b1428285170a261b9c3e78b1f07422ea4425ce81014a30023e7c06f02a20e7c65e8503002615cc1f38e348dcf173c60f411b82361794373411ba01e19ac1fa90190a861504094907d02363c3442587cf0a0a3c24289825f091a307c8ce869f0e9608bc12b81c518a223a448e85e11129314673d86eb111e0b6c45347cf8a861504335811b1e1a0fd40e084150b9609143f483fd1cb2116c34f41c1999e0f843f4411ba01e0fd42a08543038204a42e7811b0a0a307c88387ce983f41f480c8c1f202a30ec4984c1f8ec639c208dc11b158a396404a4ac587ea1fa208dc3f5201e150c09480110fd202547e28e170235212e33f81bb0b8e3c9c2e546e78ad231441fc874c82532b1409445bd8a82150c42541298cd616f43a7812907ea2d4c8d185052032179483e91911fa6173c37391628b7b04a42f285410a86070460f85051e12145427a85bd215a1f3e00481271746287c3e750ad8732453c03445bd8cd615cc856910713ea081412f868f04ae02542de83ec983f150c2a081290cd60fd460f884b24e61fa260fc3f523463082094cc1f247a377c09485410a86496482c866b16f23c346678eb500d2046476d523d8ad20fe44ba92710d8d04a66ff90c71bbe04a260fcc1f1bfe4644335875707363c34930923d09f6265492f523d9e1a3c2456d806b0232140c23684750b96071c133869f047648f2930c57324c146466ff82ab1eb20e5c141867d23222e42938c28b248d497e91f857518512ec60b38bb0983f0fd42a085430cd6307c786874b19ea1fa28ecc48d0d3d474e495891d0c4224c273dc5dd0bbe221a67acf090a2613dc102825f091a497c1964c5187ea15a482b85a487eb0fd429e89b11e861d7c6284ac5931e19d42b88dbf230e0a2c7828ac5220e474a3a6c5410a8649b2094c57324c204a21fac3f50e9a39ec8ec875f0bd619ac60392710e9e1d442a183a104a233d492451d98e9a1d7c8b085eb0cd6476460fcc1f1e1947ce13e8ce1069a08ac19751c38eae054465e8503226b0f9c6675127882a17127b7c67d22693c9e2b984149aeb1d7c6a14cf58b9615cc81c4c918cd6264a4afc57510be1f8c50f87a687eb1d3492583f50ae219d44c78d7517fe2b1422191bb1a09))) (q (q (ReplayFast.packedGroup 6 0x33d62b485e50b89336e0db8e408b6716cc4874cd380124912668c391191b1d8c6ee4c6d82f6071a0e6c17303991e4e335879298cf027c83a4c51873e3e7c00491f8989b15d44b94c2984560862367c1bd0d9d3056460836911552ede2ba81b708f92ece2e88dd8975f15a46f9419b935e066c02b493d85ae24f219ac3350ee92ea62f3856916f1275e4eb8dae97233d241ea4b8784fa1f3a5b4c24723392cae0d78b2991ca2c7e2ee891895fb228450a88fa95e309c437086c28d271a4c12186169097212c2814adf84322b7256bcf1120d906fe1ce81bf050a0b3a562c26122b92ac693c88d294bf0e747d049d1915a44cc47c49618dd61b2c93d88d0909711d41f38cbc8fdf065c74447cf8ad21b1a3cace2111ad1c9e145811906560ccc1d8443da302384c77e43f583061b1a1ddc5730aea01a212fc4cb141904a62d1869f048628a208dc8eb11f628d448f40918252024408d83f50cca03bc12f843d077615ac3188a471b8e47b464685a30c2e43348b58b69145110f603787950a2e3c242898c891b12123434f8229046608c44b68b7300cd0eee12f80910cca04a439385171e1232241dd8d8900e2110421e806b0c3234140528a2916550eee048812907ea2ca483e83ba8f2b2d3427d84fd0876042c64490e28777097c08d83f501de02440948b290cca1c9c28285171e12144c6448d89077612343ca87630d350eee048866502520eec3ab4727969a431c8c143bb8776091c8638adf0a2e144c64491d88a7b177480a425f82360fd4077809102521994747853d1eb2015431b924d04be123434f86c5046608c41338f1a8a87067c6c145418ad648ba29ec679088226b478241c189b22832094c1290a82046c1fa81c1182a03bc39341c1812204a40bb83f50a7a406408d85430a82199407784910e4e46d442d81c1174505de3ae835e82530fd429e90190a46046c0bb88e9124a23e409487038d5a2d62094c3f501221504332811b01de05dc60a89250e063e6c461900f126204a429e90191fda150c3f48bb7222a469c3f780a10ad62f12050cddf07fa186422d80a08e0723a42ed85d3112a2474130856b0c62095e6b1869e82ef024408d83f501de403c29e901902ee095c80186c90ad618c4701892711f62f3c8324257823602441fa853d203203bc12b901509eb06bc2eb85d90ad618c4701888684af0fd429e90190122046c47290150bc617744488a5f123105de2a18541230e1f3a094c5171e12144c27a8c89091a1864114869e8143090c34f409187ea04a487a825707ea04a40bb89310142046c46b870319a204ac46183390122141478484991096067c32385a8909724ac498870720fa1c823d4cc091159024608d8cd109c613ec27e8a830992218c0a78091207a3dd47288c6d057a0b0c151470384ae0fd409481771262046c49580a101de1c0c2828f090a26212c8ac4703823613ec27e899524022a0c08b84e309923dcc431425787ea04a487a811b07ea04a40bb80ef11d223e480c88d704ae1ea428b8f090a261c0c52491ed033e16a436283ef22760a94461892508122584740863910f622542ed8c2492c322b44bf8e21170e2252381c505216a24c212bc12907ea046c0bb80ef126224ac05082570a0a3c2450f891d23da417c780417781421d6c62641298142046c09489610252046c050870319a2138c0bb812b0a2a2ac449388eb10fa23642eb8a568e07028412f812904fa1b1c0bb85131d2a3c24050811b07ea03bc381884b1d6a3154901849b19c20a8c0cc831092c32abc3b1875322c20e44578484b9de625d44e892230ada0fe49174703872e212a094c1770a2a144c78485170142046c4b0812b0e0604a4801876304d229248ca412982ee144c3818f4912c2046c050812b07ea40647848517155e1d8c1349195047241e45628671163e0e4409483d4958b1d8c351919d217e11b46334703823602844b0812b02ee1c0c558c6c915612ace133819904012ac628a902f0a263c2428b850518761c848f6819f0ade15b41998b731fc91c0e1fa811b02ee3c2428a8961014204ac80c8517124e23ac2eb8a9d200629248f6819f0d8a16a489d870305492586050825f02ee144c784851707ea258424c849f04fa3a5434591f319c20a8c1cd83971f9a06640b6803b2089274608c8bb320d6140c236869f045208cc5d7496187ea05dc28a85131e12028408d80ef12c20e5c74a89d11de6415c2d449d1a03241f43758c1f05a23a124b0c11b07ea03bc050884b04fa3a543458329015608141158229041200e475b8f1a90970aac1418f591c0e19cc3388117172105de050811b09f613f454181771096480426484e30122053c5f788631eea30a47ac91831712377a425c11b07ea03bc05084fd09f6095c4258763155a3f34562913b1816334c55884a3078609ac1e384e9007603d2425c2570f530fd405084fb158a44ec6ef8c0b094613a48789055179e165c85046a5835e401212bc11b07ea03bc05084fd09f6044412b8ac484bf1d8c3e142579bbe419c8598a49032b15bc0ca85a2835f17442eb88e282ef028427d8071181601b48c1867307321d5a050c5410142144c2468f090a0a403c1fa811b0a8603bc0d79051125624c4339872704be05dc38388d70d3e230c19c861f0e4506be08d83f501de15040508513091a3c2428b853d2032) (ReplayFast.packedGroup 6 0x33f44d38e5907fa015422d826d010500062f589bf0a0a42d45a084cb09ce138400b828d06fa000446788a5122e21cc478906b16e61b1c4cb85730fe500062708c5709ce132c00088db1162226443f88ed1c1233246b4400196e613843828001119614b462c80b184fa1b1c4cb85730ff500065b984e109ce16ac664800111423ea42968a9917ae226a000c4e109960dc430688f3100a1f244448d9f11ba178476485530a6200dc0b180eb1e2e109c6c0833d01620f7c000437d90fa225c48a88d9115e23ec475816305aa00dc3d6428d89c217ac28290b516820a3400985731c620f84549428d8a0a0a342b88575034201541fe84a7014a1f8c66e91ab06f90a366a8806102e608c411c8c471c61005e2708b410bd60a3437b8017053e0a4c11b8973189a01840098d50802f2d0414686f7136a138462b84e7099617ac4df8505216a205c04c801721ba15cc2ba8fa90fe61fac00a87fb06e228ca86ec5eb0a0a0a3437b8b41136a205c14a86c6a17f228c43888cd05aa42fa00bc87d11b222bc16a801694070dc47644817854a3ee413f84a71c620f84923428d968217ac4df86fd05360a3450188171cb2164c00990c187c238c240bd0c100aa205c8ca50c1a432116c8ca8eb524a209b285fc4cb1983237c4778871119a222c6608d68a16b1d9479650ad8a521562855c5eb17ee15c466f8bc50065429e855871d143e187c48885710cc600142e38c6d0c2d37ee6fd8a72a0ff04bc92b50799812231a835c26f16793646197832902a238f25ccc367065228de6c88a371731419668f88aea0bf286483f82b499e733cc49a5057920224243108904a01f228c1b888cc9683403c67a866b0bd62d0474982ef0ad2065c6bf868516b6315c37d86430c6240043298645135e16944df849d0b323384591500fa01e15a42f58b4104fe47a44d38013137e2d6c7ae84150cda08d2807cb41032e17ac7498569135e09fc37b908d015a128a5a0cb410ebe1d9480785690bd647b44df86ef07f2015c8ed85a1153602b468d85992002138437b84a719d6125c77982a304f645125a0d00f0ad217ac87c8b410dfa40bc1f08abb051e1b1a822c86f11e22d3c4654ac3a4a22b0a817c5691c5e33d2807c5690bd62f149234ff1881622da7f3c07104d92ea667a866d1751391e1b882b497c3127484f4b9d97c2293c4528701060e21cc47880b913a622341688fe7199e0f8447084a5006e13545ce4be19c8e24546fe8a4f114a1c0460389170602233c1b88c5717c13f9e7238915149e22943808c07122e0c04467837118ae3f9c3808301119e293c603830705a23fc42ba87f3014a128c806d08709493fc6452887311e202e448b837118ae171c0d182b49fcf37f45f04fe58bee274a0b6cdeb14a201bc77041338266051c0b64fcd914a14a44514f93898a13040ab8f929f373e6c7704b2396462e6439e4fa18e1a1c3c4824f1d85123c727cfd0ef00ad37ae2708deb13613e6e037815714a23d0a7c9cee101aa128c008851d07f93e0e4d8912309893dd605c86e109a22e6a7b9c4e721cd3dbe0cf80569ecb05cc6a84e0989ce382455a4f33815e0aca0afc50902bd386e24b8f32988309ec17d8e1b1a8a02ac273882b0e0207940f982c7188203fc34b9262888f48fc2234f57957e489a716c1570a95154636283ec8a97152c048855093c31d8c4f04dab9e923cfc02b4d79831e06d40fe4a2780220372502c3ff0b15161e0c391370ac2161a2ccc0ad11da3dbc43f884311b63d5c2cc8a0511620b5451382a71fce065c44c8037094604bc48b84db02c62a6c1fc87eb1b56025a513cf6f10fe210c46d8f570b32281445882d5015a014c74a813b118e364460c82711c3e23f2502c0ad05de293c80882a30b3a04ec25445999eae210c46d8f6f10fe02b402984cb09c2245c0b18a0511620bbc15185991c26242c6758a27126928165028f6f10fe2ad405c884311b60b5448b8163099623b42cc8305240a22622cccf571a36166448b8ab51ede21fc05682a50b3e35e47164a05956a13842658f6f10fe28144854f579ede21fc13d8f5711620fe468d8a9b1216132c55a8eb7891e3ada793c3011a4938b649480511e4e3d947b782ef1c5a21fa7b2c6c5015a3ee415185971ec938b645880df125223b479380390ac245b470888989af312ac47684db0be202b42b4884311b6058c7b985a11c06168c1fc8899032e3d5c3f582df006e35e43d688b09af315a42f88e031086014417782a3025a025c066926d1af201c47168d4e9ee7210c46d8163095617c432189351ee6167c68d890b19d6289a7b9c0ad00a62aec67083f9118e3d5c74882ef181222c27b7c60700763c82793c8ed081213342d08e0307de0fec44c803b00ae176c7908c2510fd3c86056830709ce3c1c07f4f058d7a3842780c26d0486091c1944efd9df601c41248d630d353bee65091f49de709f41518e97015a08e402b4eb789563ada502cceb14093ade675878895b702945eb8adb0ae61faa56acad50d0a1cd26fac56b0c76169c0cf81971da6115c02b4dad9b5a37d2744c2d510f532e631b8cb90d39275e5f7883313ad3a0633d8efa9ce317a47014e51872e1d4a720c88505ca21aa71ac2d1141919fe33f874e9be715a47dd4d0d871e34326eec673233536261f384149b07387c4654d2d822e32f2323c6470d3d)) (q (ReplayFast.packedGroup 6 0x2e45cd88cc8d1b13440008b4e877733cc0489056866b09f400780a507761294251818b08c20a3602885208163005418282ef0e0a00045a085eb137e02c4853890c816317ac4df8b41000200541778305051a02c419a84878ae22f5a19ac3350e0a1c6424390570e39121e3828529143e454219ac8d11202391445340b181620cd21ddd1ef16e50cd65eb857304fa265c3fb87ab014a47bc81340b197ae15c413e89970e0a1b6c19a836706e241cc468872701610cd62b9873f0e7a148c32990c7077602948f790271d850a363828001168217ac4df871d1876187c5fb85710cc63ab48554083866e0cd2018c9350a52242200dd08311a900562f58de309962c1c6ba89bf044e138401c801b156600c400a88cf114a245c48a8dfd14e623c443988a5119e148c6758f09010500560188227007217ac00d8d4d1566378c2708b071aea00045a089bf051a148c6758fe309d63c2424388f311961b344fe8015116d121e291852d11b622c443f87fb20f10a360188de309c2089c2f584cb160e35d400089bf208a107414689a711b510763f9887c851b17ac4df80011aea378c265822709c200c48228c570072006c5598b410e0a156462c8a11051a403c78487ab06e22f5c05885710232362a146c7ad1c8a217a018c01b044e00e46f184e10bd61bf42658b071aea00045a089bf04f6307462e81bd1e9a0d9c2b8857303fe02bc427868d0b960ffc81c884b19d60a34018841d02be411220ec921121633cc3668c7282bf1b6425a4031922e23c43f088fe8037378c27082270bd62c1c6ba8001168226fc4da803119d6257c00d88cf121a245c48a88f111fe1b344fe88bb091e1b6413d89b509962bb425680af07fe27fc59a839523f225cc2b9926b093a0fb200dc5eb137e00046f18d75044e13840188ceb099641142f589bf168200046f18d75160e089c27089b50062257c13d8ceb0996107441c87fd11b221ac468888511b6232446680370bc2121c2ac815f07e22bb405780b301c20b2c00d8aa4883b17ac5a080011bc635d4583822709c200c467584cb134e1b642ac816310ea21f4436887110ca178424786cd0ab212b41ff841d17ee2b6484149a7969e21fa4afc4cb12be22c447e887f1d6e242a4afcceb12be233c6fd88a492bf33ac26590bf208a315c675848f0f5a005c25683ff18ae3aec30686531f52171242fc16310cd1eb624791c687bf410c46740319bc6138411385eb160e35d40008b41137e0f7c01886530cc640043d685730d8e09bc13e827b146e315c39e88168fe723643f988ae902f28dc46d88b111fa21fc6648e1e8f5b26d44af89b50f5900c64da803107761eb684d9246806313840098573199e171c1f0840f1a3600c42a586c704fa4292018c9b509c201b40e3827b0062126c85b43df968226d46f184e10bd60f7c89a83bb247e449a1ddc57518020eec0358f0c87bf2d046f182270bd62c1c6ba89bf0ca61eb41ef84e118ae377c4da827d216e126c40b43df89c20f7c8cb48178f5602c456d8bd706e22ff442f47ad8ca6377c270827b216e02643d68b310b7e2f5a3d6c4cb07be245c46d889910fe2cec47643df89c2340c36c88f1119622246cf8ff111f500c65b7901713fd000600082ef16820f7c4da803118022f3a2a9c8f111f6141c477403180020bbc5a083df136a17ac52784e1044e09ec06b9209059619b40e18031081e333a1efc00105de089c01c85eb149e13845838d7504f614144df8c1d18ba3d3490f8ab31a9a0d9c0aa85711ed20e9c8008ce719d6152414683df141e34621efc9a711e10a3678788fa800317ac00089d309c200042f589d309ce00046f88305160e14145a085eb137e0a341ef889d114e22bc366850711461eac44d8cb50c3e154c83247ab84fa1b1c7d48ec31bbe3ae21efc5eb137e00046f88305160e0a341ef87ad060a14144a880391a9a269c3d5881711b2141c466899501611eae282887d0a0e21c485889950f55269e28288fb0a0e23bc00ad0b1132a005240bc5050fe6141c30687fb95b6242c85984a68fe724d47f186b914e51eb62f589bf000237c41828b07051a28dc2f58305160e37c44df87ad0fe624d483c887e8fe7408c3f98a7910dd1fce16a902314f242623d6c8db11962a2c45943df8bd626fc0008df1060a2c1c62b852319f61eb446c88db0e0a00e46a683df18b11eb667d85eb137e00046f88305160e0a343d6893510fe0b5401c8d4d07be28dc6da88c68f5b37c42a48523060a2c1c5399023200233bc1ef4553a22a42aa1efc54904fa1b1c2b98a6519b90a364e984cb119e229448b89151bfa392c452887311e21414041c0b9122e2bb447f8e21167a22ec137899512a242c44cb87f2800314142f589bf216a00040488d750ebe301c168830716b6132c00b8083114a21cc47f88f1091e1e242918c908107132c04885071981005e43e8915115e24247ba88fa8003141485a85eb137e00046f182d1060e005c041887d112e23644578163051a306404c837d91d60cf626d8ab6851b24d41b888fb0d722842041c5050002005c2838083002e17ac4df828d0946128484d80a5067a42ac823906722750cf62b990c0851b242c45188ef0c1a2332041c505000217ac4018e6b183202944cb8cfc802f17ac4df90b51682233c4528917122a37f45ce83710db6200c60c8e87014a) (ReplayFast.packedGroup 6 0x31c60de85ed18b907362fb84e71d4600e40e681fe8cdf19bc336800897b315c4336876317da2f6423b8c711e8a026a62ec5711bd9313e2b88d08986f0bb46b04c0198e6233a5fcc6c920d92fbe2ee906c9753178c8364ba389ba1baa5cec64314e12e5e0b981c6971b0bac63c8c4314952e0e38887171467236c04888cc8d9f1b3c51981bd128e267c0aa82cb08223e8a5bac5dd0f591f8e2a385450fc52dce1fc85a0967b28dc4f342418e76090439f4b3b899e1562574c53515d128d61cf800893b741543a8847f0ea5270e1fe84a4931301c41d4496985de0a8a3a1c7650e85216e25084a308c6007a429ceb50d8d1d0e1a8873310a614543a1485386a21cc439984650c9e09f40078853189e015c702808f1dfd214e028813903151d0e1a887310e6609f44b4822f18851d0613e835110a51ac63a186b10e81214e7918ea08c9f09f41a887310e66270c4fb864f025e42340cb9028908f1d845d68bc1106739d401641ed82c62e0a093d20d0296215c0f6803a801714a454c4009805a414459d8127001a002c004883317f2214a419c8331b5e00b482882e1106636bc016905116762a348da47e3805a41444198daf0f3e214c17085d916761bc23cfc79f106636bc01690510bb21f8a41dc0c71bc120ce01690511676049c4198ee916e920ce41d87f7805a414442388531676002c0068009006620cc4c486530fee0b5c37885cf0b962cf442d49d7845207ea4c4c8471312275a3fbc8470e722fbc006800b106600243fb82eb2442389c16549d7805a41444298739018e2fbc006800b1066002488c874306ce0dc43fb8e27059d2626291852d19a63e1a423c02d20a21e7c59d89db005a41443cf8b3b0dd51f8e59d90148f3f00b4828800d001600243648bf90fc51afe01690511676275a093c9d7174500b68da800d001600244c48127108e398401686070f3d00b6004800b001a394c7c380331312049c5d4885b08124704737802d10a628d45ba86bf1c1d211e005800d0012394c4238f8693130024005800d1ca63e1c5b98e61108f28d45ba91c11cde2cec006800b001202e45c687e30eca26245768846971b28d45ba802d10a647045c68e6e96e728d45ba802d10a64704737800d001600242738cfd1f0e2dcc3b28ba3171b183441d4b738012002c00684e719fa3e1c8e08e6f144a216c2048b9721d636ba51ac091108e0024005800d1ca63e1c24791c11cde2cec51a81270be2301c273883b1cc214943c44a358122211c933885b0012002c0068e531f0e102424791c10ebe39bc2b18a350f3e075c6248e60946b499c42d8009001600347298f87081247047078e6e8f4f194c711402d8ed61e9c0168b5b1f0d00b68da8b730f4e4704737926710b620cc006800b001200b44ee8daf0ed649bc8b98e608f4f20cc006800b001200b44ee8daf238239bc5b9926710b606b436f85cf0be246d43d38b8d146a3e1a5c6c00d001600247294b73906600340058009005a27746d791c11cde0c0400a89bf0be246d43d38b731ca63e1a5b9c85b0b9e06b45ba86db146927762fb89dc967746d4265800d0016002467e8b3a967b175c8da4b3b9f0e133441d49d78d9228344ed89d710a5276e80a85cf05a200340058009005a20cc59d885b0bb2276c3cf4b3b85a200340058009005a20cc59d8fc70f3d2cee006800b00120b6c67287f693af00340058009141a285417089d70fed2c1e028820d1dcd1eb626c901486fb0c1400a43359fca0cd42f58de3160e0df4251441d9bd6476a19ac915083a138419a918b0ad6299c73587ad07f22a6a19ac92709c247c4537827d1b7e335c19a87e3014a2cd6252846118310cd62708e951b7e0cd43f14b07922a10742708701060a2c1c40184a51682421a598c8af18d221f447d8915083a02447ba8908960f17ac182837c960b107448a437d912e0b4443e8099137e245446c816306f907360e68200883b107447d4adb84f63bda56cce69118a09c445747aba33a1eac11a4ac38192031492c802e8dab171436a9242954b2b0c928866f186d2a4e25f815716f11d9e27083071e4202ac07380fb01fe1d9c714414b860e09ec5c68d610296498a532c5691c5e353a519c947082206f42f4856908fa1b3c73e9247050a30f46879216941f127c15349b585f231ea4d3c497027615dc23083e31a62015a4afc3f9094e125c2d3485f88e2490240bc845012221823f9c7090fe51fee29685250fe722c404888a28fd7306425283fb0a411eb65e2854d17ae33f41fc8df51b311c9e49e8a088d1b138474384a31bd605b4770853f0981039e2738f211cfe315475780b188c21482000c015060a0bbc0008b410bd626fc058890d1bfa429a058c0b1002a0c1c18282ef05a22d042f589bf0d1a148c64888db10fe22c4393816309a202e42558ceb0f5a09f40738bd7132e15c42b987eb23de2c1402a8ce08f5b22c44638271102d1eae246805504d91c9e393868d0a4602c400a830505a217ac4df88db113223f40b189b111da02bc26d92048d1b02c400085eb137e1c9c34688db02c6156426d88ec8d1b1a340008b4101221d7c3d588ef1202432c50f89048f5717ac0008c07099619ac3af8c730c3e356a346c68d0e4f005418385eb168221d438c8001137e287c6d2848710f11a36058801505de17ac4df84d10d1a236c44e80910dc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa1c681441f85be107a1e9c35907a519667b684bf187914be0ac924887633c8427380ab15210dbe48b81450f690cfe04888ed125e24a42b38e7f00720dbc49085d307623f9455a833f09250ec604888ed125239fc01c836f1242174c49785671162226419f8e2286df024473f887f12520dbc458433f9cfe00e4048887f11da24a4458833f06df17c48b68701113249bc55a433f8122245c4768e7f10fe136c45888db02c624a40a2889924de2ad447e920315ea1a320a2c5ab01223fd460786530bee001c7f284e109ce447c88780390ba643d443f88db060a2acc0a288b116ae29da0a2c163012224bc32b86590eca43ac6798935104a1f9427588170b563fd405c8a1f076232d4287851106660cfc46387751fd240a44a981010a5e0dbc0a24a55921e365448b496586fa1954487837d0caa194c00388d312ca43bc47a40078bee0c2c003876b04d60734038919c92cb0df43b2905301223fd432a90f10bee01941be852d0db2188465a88bf09561834454896505f20a0c63c8e5f1e1206d48f58067086e2dbc52a82c8a1eb02441be910f08121954629876520a6303c73f8c6911aa183445585b116af068c72f8b57178943c682986cd1fe93b2e76588faa1df13847f250eb92421b3449a50bf96ca2c2429183ff1e8530163628c05217d439e2b984fb1b7a40e4871c66f0b951fee45287fb1141323e27280c9191d43763628e4f84fe393a70ec4c31c3a03da860c27113cd42fe2b9857500cd42d62088ccea16742cc0488765200142ce3b28cf88cff1d4c515867f214f0e6c0044cf999f2429c4964fa19f4224bc389890aa15717c460341b18a8a06c2853c713121119ee33c867b0011429685285470a8a46f400450a58ec21d4c1c8838f0362002284cc5f5241638aa727c27b05023db47184b218ae2393c33a8bed02b2152c4ed8b2108f62ce2809c86909b622ea3b2c7651e55335616482c719aa003c0e4405f80be124469c86711c5931468098c50a10723bc50888fea0f314142ac41a7816e069a7c9c4c1098a3e4c0ab8ee1094941de35e848f11be222c4518e11120541ae450848f1145414647e848f1215411e2948ae2a08719542495027919a0db445c5017911a284444446b58d6a1cfa04bc09700cd40263a881590e9d3fc6004854b0ce6264a066c1590ea100be066802e9e6b3cd4460871712093eee18282a29df7094c122869c9d773bec75d85a29f531d845a143db80da0f6a7d1c465047232245248650879f1a7c1e7869a9f3f224c310888e977f1d745df8b4b1f0f39bc3a84e5f8f66397c4db4f6784f640227a2c2d507693c8e181912e982f2d3c43d4bd197822f4460b80089dff1aac7084efd882237ca77bc4111f753b0e35386a921921cfa75dcefd046209b275cc00b11853ade136869e9d5b09fc14080669d2319c40044e7d814e0bb41514a0f941e1cd2618c6af0d4e30c273acacd243139be23f854a9cd717c487c4e698a522d92730c5290ab9394e7b782a09c9714b4057815e85170a2c0334e3f802615d46a84e2f8b2e129a00cc0eb01da022400c49898cce19a4004477380de26221f9c77307e61dd2714c27d065d389e01c81fa9c3f174483644598c2e187422c84448def1bdc2614e178e9e1d4461081590011382674a829b094611842524dfd872638fa6fdc0a90276128a07dc4e7060e02ac07d4df589ce1e426f6c06f00e20e9a6f0cf751215256e4ad8f4c9b5f0cbc1948151075136a61cd8399001136962a380088147028c033484b9cfe0d3413e88630d8e140c1978613109526565a6899500cd367e2699004828709ec1778e9d00da05540e487b2811b3a4c13d901113ae3a740469101028636661fc85a493af15a455d85a308c63a420b5cda902d51e7e1c8838f0f3d06360c689d721ed1a0634089309b17131454984c09b03168c2d0819f1aef0fec02b4d69a2aa00226adc2390341353e9298b78875717a41d546038ae2116474d86029a9b24844868529120134c61c283289a3317140f285cc9a1f0e140044cad80da32b2681cf6d0b9a304c41b4cfd926623e4576890699f721fc16e88b0998b331467d4c1382b2304a67dd0770dd50eae2b48ef680d30eac619846308ca3b0c17e806919cf06dc672c18f0bda09ac0fc4cdd9f223072034ccdd00cf019c0344cdd87563d9a669c0b915d930ce17e8d251e923e7a1d5c2fd0d8a09fc14085ed248e0eac4f88c3307f2118c70b8dab01560a5c6694c338bda0bf41358c3308ca129c0558297246130ce4f885ed07562d2470b82fd1b56015c055806b80722aca034c06b00d20022583c53515c50eae1d5829704fe02b405580a50ae20bf49238cd3160e30ca301c6030b89334e2318c3380ae099601c8264960f15c433b84591cce0fb42e1803903f90eae2b885ed0cee3be41d586631ccd00ce019863319a500ce33185ed00661a6c2b8851b9b0a1852019c5ed0cc615c466e86330c2e185462e85c5036e0f9c019851b00aa35dc55f451b8bda337431985710cc6185c30a8c5d0b8a06dc57b923f0012146c0d18c71116224cc3b488db05ae031c02b8b071866231a28dc3e70066014c02881071d362afc28d91fd09fa0a2c6454cdd8eda313c669c6311242447448b893316ea23b2627c5ed04d6313c33185710d3e352c2e24c4f8cc6014c31a869f08a6313a660c10b0a01) (q (ReplayFast.packedGroup 6 0x187c44b887d05be0b9446c91d304f61dac5108e771f220e2c581cb1516062c94659900b077a122c24d849d2036119a581c27b1606068258ac76b04f60d5c134816b162939de43e889705be236417291d30ed60b4484e83571ced42767b69065112e21f417291d313fe02bc16f88d90ed643e44758a2109960b4400a892704f6347c1ed834509c223ec842ccd50007102400184b3091e415a7b6cf6d112e0b6443e4f6d9f3e0b648434d1fa10a3e7c84382d905ca347c7b691d2a10f21e43108874a10b225c43e82e505b2474c8328f6d8f6601845924f418ec619ac34d84710f252d0e3b1866b16853bee33585e51afe1d8c5d78efb172d3b46768814f001d3b46867814f02393a7e0c982a682bb155c2ac844f02b9386e20890869bc317a407748b789a622da652c5ed04d6361434f4c658a6e0dd439f46cf85f21b3a5e1c76b0f41049e09387651682231445e8b958d9a00025bdc2ef04f60b1c4db81551c012dc6177801495b709ec92586c70ae6019a502c15501ad209e66f8066883b3ab43634127883a049c13d85f1149e43e43af8826913703447e4441d913628144418127117e17c420e875f180e2d6c45a84e715b622da2dac3ff0b691076502888311362dec3b588b305a628dc46388bf035a1b7c09388b501f6176c7b68e9f16e210725bdc1270be222fc502888311362d6c45b88b501f62b6e9378868940b281487788b6940b281456d830f10d20c2c459889b11761ae446380911eea22e256dca05024e17d456d89ef116e1d943af876b21092b6e6328126940b049c2fa88bf136a138445d88b7034e231c29688270d8a02941fc85a10c622d9446048279176138445b88c70a5a22fc0938b6514ce23023e0cadb20ea3a4c200c56d00cd069e3af8ea2824f22ec093875f1d4e049c04888b90eca231428388bd0d9a069c459886916f6058c57984008b6f37ac252440194fa30ea10fcca51c3634fa0d3c8bf024e1d8445a81a7178622da0d3c091175622e2093c8bb116a049c45b88c70a5a069c44d8765202622fc36b88bd0f8220d42e98409099a290425a840121f9069e09388b7117a1d9480988bf118e1b5c3e08835043e1dac63487a11176220c4d4886916f622d42968037081229041f8808b895a12d42c5808b034d087e09388b7117e231c36b88bd043e132c45d88b50a5a174c20484b50b1602bc0d189b6843f209c09388b7118e22fc45d852d043e22e42478edd1169087e0e781270eca39fc177827b149e000c6718c3f19a9049e3b284e1043e22e42db89c7024d209e6c98882824f231445d8507118e14a4459812710d22dec5a745b7917a22fc87788830baa226c45f88c70dae22f40d685b70a4628147a145b78eca404c2708b4519ee231a10fc4e1117a1d9480988c7117e2e5444d90ef110617540d685b7000614ec29f8ed1163223044139147043e3c222dbc4e10dae1bec3b5858b07fe16dc7a14dd18a4626c25cac4e1172a364e2fb8f40972b22f43b288c50d9a22fc4638563110617546e888c10c42364c5ca8e869b2718843668d929ba313846f085770886451c28b8f091a12087c4c48dd101a626c26f0cdc109c2378406889b10a76105a35cc6b914f1417e89b91e49e6b0c3c2738c628e2b1c5479a5013918a2dac0488cba9fd33ab41534f7d8bbe4052505c26b0ec60e3451c8fe9141605247be4fe9871a0bc41ea453986ea14e238ac0910e293ede2b98575220118ee31d8d809f3b01a47014f81805e3dce08380969edb1b6c82f4d65895635927b4c4d10ab9057e296815e9e43407c90940a18cd202826f0c0a521d92ee63068de0931b3ab44c646938e162ee2124c2490d2539f614291fe9bfb044c92d4c9984f639f25bac6cb16e930de36c8c98974f2e9c1454b5d850637f2143c27b186d048633a8b5c814b0a140904067814a019a086c10d00cd041e08380668227044c03340d181a2019a04ec09d00cd027e04f80668233046403340938126019a047c08f00cd04861438066810f021c03340118022048208ec0110239048e008812281b3004406c400f801e0472772c00f0245035600780d481af003c06b40dd801e0372767c2e520d93b1e46189fd12612c6e43e8897163623aa633c27b186e032c42b839f073a3e747d58f810a9a07246338066832306447674e81818e3b1a72fcee510f90f4e17e83d29c7301c4036854b1d012eb648489150a4a23ea3f1d255126900b63f191d7005919e63b08bad0e9e1d4c33c839100593656457889711f621f493788ea9acb3f54889910b09622d6405c886c9a073324435888505b2227266cc8a510e61e244784bc5978a335c0334b7ba02622d25b1cb63148a019a087c10f00cd2dbe74980a305452dae8e58cd911892d5e764893295eb0a2c5334741893e48ac784428b85120a2a09cc13918861454052822b0e812a3e5478fb695231b14165817f1d3929de0348e70850302a428b84a281f702ac18384e700763c845bd80fb029229dc3b380dd1c720a041fd8e19213a0a923b3c76716d529de07d830709ce2dec0a48f7318aa0372532c0ab2141267e27387009317141c4bb4353994a0d4c4c58c430e5d24be1c383d68f6b139c37f40c5818a3da2346c0130822299232cc2fb09ca35944a484130cb2056434686c523f519665b186588d1b13944a484131aca05648fd899f050a) (ReplayFast.packedGroup 6 0x187c38c89e5081e415c28384bf19e6172c85083af2109172e5d486bf0cde187c3e289e511821c6425f8cf3081e415c1eb8413152a172c2ba81c71596353a5d4c66f0c3e1f144f288c10e3212fc679840f20ae098c59dc69f1597120c56548c189b2421225fc7631e822cea207c7190c3e1f1433783d7012233cc20784bf1182428484290f704d6329434f8719012233cc7ef908521ee279426c83d720ca12fc1bc866f018e1cfc2918a0d05ba421c36a841314ba002424684c315ee06ec22e90e691831c6467989e515164192207c0910c3e1f1438c83d720ca2ea41c186bf08d2230420790a0918319bc4608ca108262a5428185cb0aea11b45f281c69753024430f87c50cde1c641eb906504fa0d144ae8329022223048508ba908d2103e842871919e60f047ef89e5018e0ebc288840e975300242a58263040a48d434f845d00ad230633790b5023215d454a9258881f2b0c1bf840e8f8b1c642f680030b9e2fe237bc4d30dd912fe460862111790f5e30f8719210a0f5c25f86f719e61f145d48bb78bda28c4135910b0ae6311a3e2c7190dee33cc84287c517533e7c0018b7121f92b0e3158627123526962b98bfe8f8b12fc85083d70bda28c48858573082a2dc484e46f7897e4284842861f0e321bdc1c6839f073a33a400487c523a6134c4d285ed176e28324d2c4d30e3243d237bc61f0f8a1c6425f90a1210a474c2698c1d21e912fe1eb861f0e322ea420880a5097e1bdc679809120ae279428387c520fa26947bb8f59187526961558fa516cd1bde5d48411014a12fc4d280d3059e06f47cf908516e2029406982c905a21bda4d2c4bf1752104405290850e32363416782c715860b442f585ed23a6379c7cf46f78e3243f225fcba908261c6425f86bf073e33cc8838ba9134a1c6420984bf0d7e0e7c1eb86f7037a1eac5b8876c8def2ea420984bf0d7e034c20880a5223112fe5d489a5082202941eb861f0e3207141ce824719e612fc8838ac30d3a0b2c37b876ca20f1c642f691070bd6474a25fcba9038a104405284bf22330b2c16889e5210a1c640e09118a23f2ce406882c50ae617325d4c719175244665b891d297531c641eb910b00063e7c84286c91751442e2f681bd0b95441e84290f78e3243da207c241081d43f66f391d287af1c643358cf316e2474c33783d72142034c8428f7f21ef3e7c0018de687af1c643358cf30ca60f5a87acf9f00062a3284ecce90e32474c84e8bb78cda1c6400182e3176e28c4843857301863dfa876c66f106e172a84ec9e51b3f133c5064557941a0b442ab4b1f835e2c7a6a7c26b0c3e1c6434f85cf13ca42146a2c4d9200932ce1c682871415328629f853b0011312e48c862112452dfe7888bf88837106c038867108de08d23e2c5eb0ebe1f143358c9113ea1a6c1cf847124cd0f5e5bf89e480e70bfc7a480a700e60f5a59dc66f0d7e098c34e4ac38822104c069925901a1031626284c1019203146a7495b8bda421c52e84110e320b444ad90652416474c16b88d11d5a027c04b8151022a054c0898f77117a33cc6a68ae294bb10442098ac28e0f421c2e78707019219bc85a85cb036e4242383d0870e3241942e7861f14ba474c16b870711a233cc3b1866b1d49297627284c48e0f1c6483285cf05ae2344383852309911c1e13586db210e246c383861f0e7e1cec57183670ca622f436a85cb0d3e0d1423881bb17621afa4adc0cb12b63d3420880a48aaf06bc48c85e3111e246c3138629109a1f4c40880c713ca1c1438c83c1075e144439f873b0efa1dd41b3865b0fb20dec62588bd195641921d7c71914ba000c26983c10db22794382861f0e7e1cec32985571676120c1d78d9f16ea173c4688be584d61a7a52ec4d314b9279687a890c881f103c48d862d0efd103e314862124490f06255852d1941000e1688003196635147cf909d23a60b6c832827b17ca2d2c33783c1050e27948a182c7214200240e180c3081e333c2e78d9f21090f065f280031a8a3e7c84e91d305b64194659827b169619bc168861f1f220f041de8e18994343d47eb43bd9e920ef489443c1996635147cf909d23a60b6c832800304f60b441e08e1897cb35147cf909d23a60b6c832827b1966000c168861f21da0a1c42b802102e62f9442b8287004205cc80d827b19420ef41504ca18bf23282876cd45213a474c78890a121da401287ac621122143b616880031966351484e91d31f3e0b6c832827b018e133c5328e1906ae01841638367071a33cc52a8c9aa14323dc31088f2a13b32cc0018d1f01f54216473862111c5350e3b58d429a8b225c0018d4520ca0b6c07d91d29b7709ec6dd501b9f220a1a7b6c0af11f624548408b9a9a8b23ac0018cb3123e347c8e98b751229347e3b58d449967000c1688d1f112e32cc46c4d1f80060b447cf8d1f1966234273bcd3d16b1347e7cf800305a2188446a8cb385c2474c4e5c03b0761000e6598f9f210e0b7c6748f6d20ca32cc8438f9f04f60b948e982d10c3e1dac4e589c71a86132c58189ff015e011468f800307b60d1431084e1124623dc84288e6808b01541ab80451629000e6598f9f210e0b948e98f6d20ca1dac4e588e305a2350c48c861f160627fc05789c7099609ec68f83db068a138466a800311e52c0e1c4838b00121dac4e3827b160532ce7b6906505a2))) (q (ReplayFast.packedGroup 6 0x15d42b98067189925a63e3892092bf138460c823f09490ab61b482710559256e2708401094a165c15347c786021f1a460c5730aea019a098ca99024d03de2738131013e03da42acc73121914e636c853887630c1c1d8458f8802163c252483395b63b1227cc28319ae13e23e8d00320d913e65ff8dc1132a04645ae85011c4a002481b84f88d1b179c34647c58cc6185a019c57d0dc6345c2e8803312511eb63d68b5509fa140423b80088f5b045c4cd477f8e0e067c50084a505460fe47564707854a1c1c15447298a4a14b4519471ba2f233bc21d86350a26140488a81188df309ec4b444978276125c37c85a70e3635da37cc707054a0b4437c88d711b215a446988c90bae2fe237cc56911a6158438382a505a20c141778885113a06b436f86f91d2a22cc138927709c23ccc7e446f9892e01542308a010df216a238dc19f00aa04ec24b91e50a411c1e362895f1d591b6e36d868998860d8434446db8db61ba64fb80ad06c6129c2cf83f91fd11b6e36d8473080228fc2d344018ade100236dc473094d1a2628f8c4313ee067c34482a70d8a3ab435fc3f90b4d1a26621819f0a3e27dc24f86be8c9f193c13e868918861ca40cf8a0f054e1afe2d390db08011a2613e8a4b13ee19340568ce11c5e1b1a33fc74f0ea20e6425f45ad89c2378a0c6c1b7031914de770912b138512ce12a8ca8881f022411389bd138e31a42e785eb09c2017c8a68089137a17ac60785cf2166011436685830e3e061c593405f8bd61dac17a83db00bd03ae13d88fd12520bd43d989ff19aa07240b980af195e12cc09590508113229c45580890ed603ac2f589ea81d722a407585d3113d03ae45488a5113e16b404888a31756172c4504089914e22ac366822710ce2274207808905a214dc44088a502c6000445480eb113d16b62d688b081d7229401b84db01d602bc2d688b10122228c2838bab0ab2374445045ada17e16b2310c6710acb429c3a94537860a022620788a71156159411380890bee0054452870109c214dc45045ada2ee2282044c89d10ce33244408015115242cc455889f006e22743de88310b5a228427086ff0ebe22c481f88a509b6058c07580ed080e2c64584833d011236da2d6c8ab0aca229429bc89f115222ac5d588a320860cfa207c8a7081e22042f0889e881f229c44f85d306fa22a21ddc507143d089e18383af113e229c4558565044e22a42e987b50ebe22c432a84931142486c07d43af89ce0bec4e387010bee272a022c04521090cf61ba8c80808b279438c83af008a474c58f907d0f5908fe2308eb4829716c411f85ac828b0bb470c4045828a42842708fe50e320cf482b83bb008a33a4859814b0c420d0448d86cd0e410eee28389e482971c640a59065081e3e7c0d6804519d20eec84382d50dbe0cf482b8145214242cc5618621123618b433f802d19e601d4330865f0efe14dc539467f824e305450c4621875e3e7c38c814b20ca0514850804519d2103c3108d2719e600b41e0c81b024d00b63af8bfb036200b21ddc7190296419419e9057028a42840228ce909ca29d44f2875f1c8a33ca0a5c14b028a1384850414b8e320cf482b8145214201146748a211fca1d7c01d8cf313ca052c294850716ee421a19ec14521420114674871909c227941e090ef094a3e7c001809907763d2c84381630679155e2708a4e8783051485083bb09c2187c04a8a4e8777051485090ef008a1c640488cf30dd2419420786d7028a42841d784e1181e3e7c00181ad1c1e275415a4145881e102438c83c113ca05143e89056828b1c644f283bb0782103c20486dd21660ebc6078a89012239fc679908716ca215448d85d3092629040a28f9f011600dc1f843bb8a5a14941dd43c1899a2792022d0850e32155c8e985cb21422f0c84384d50e32155c8e985cb21420f04207861f16b20114247908720ae37d427380951281011620787190aae474c2e590a108120f0406f8045161e4192022c7190aae474c18083c10ed6103c1d7861f1d462884581827b07b60b242708045015e42846298dce8783279438c855723a60f04679852d2142172e2708b448783279438c809120ae155c8e9876b0a4a0f048504557881e1c644f29085035e3512072c0af01c912fe2a28da4881f0ebc62543d7800641b2022c9c709c231a469c838d137a0bd4048827b008a1ecc7938cd50392015c3aa8013057e19c4344844b0936127423343c1a37a06c441943af8e320f5c832840f0cd633cc36d8653075e474c2f590b30e761cf4374876b16b60f04850440f8e320ebc8e984bf13ca1dac674840f19e60f5c8328557210e0b540b186e90002170e38d83b48aaf1c641d791d30bd60c1c4cf44bf881e1c6467989e5075e474c2f583d720ca26fc0008b5b19d21834765440f8e320ebc8e985eb0c3e1d7c34d89e5097e049c6ba8a85081e421a25fc75f0cfe11c470b440f85a21c641d791d30bd60f5c83289bf180633a21d7c9e5075e33a438c83d720ca230450a43af93ca230484289e50e32103c3358cf3075e1b241eb906516ea283480a855705a2000c16e90a10e0e256c2e18ce4881f27943e2861f0e3223042078cf30ec63a940018a0c881f1c642079057118228341d7806f0f8a1c6430f800304d61a7c6c2848d08ba36f2207c8c10f8a1c6430f8a0d000609ac59d43af8f8a) (q (ReplayFast.packedGroup 6 0x20f46cd826b05a2014c1dc81dd10ba0d6c3b4864907aa0f746998f9902ce117435987f68773008441685cf0bba175c42688511492270a0eec6c914c5076e010882d107a017402d8059008200f401f8c5f16ea489203dc66d19b900861dc88590042210403d84cf109101ee01088411a2e20ba010c3b910b201ec172882905b620c44eb82d100b2016c01f805d007a01041e78b2d0bb2073c42b802102e633a4654885c80f720bc02c805b007e017401e8041079e2cb41dc88590bb201ec3ff885c80f72124664805900b600fc02e803d00820f3c596807b00ee0ee442c85d903b606b4418827b03ba061c15082ed193e20a2417c861105e3ba442e482f87722164364805900b600fc02e803d00820f3c59685d919011eb613d882e877333cc38c81cf107a00ec3d683b91072210c02c805b007e017401e8041079e2cb491285d5077220e441e85cb2349157e2af88488773073c1d683b905a20b7c4e588288773016402d803f00ba00f402083cf165a073c1dc918506660ce41b3883504fa284c418837110c200b43af87530ea2322c7374a1384fa2c943d98173039201c41258a88879f2c9c566885d14260f3c13e883504f620c452c807b00f20da41db4acd96062b32593cb27159a3cac42e4acd90b21b24625906d14b30f3c4eb8acd10b1275e16d827b10610f3e1e789d710b200fc020805900b6017401e92250bbe1b2c64049d7807e010402c805b00ba00f41e7922513ae061c5668a5903b92b361688014879f0f3c5a08858879f20f42f189d7030e07742f289d70ad20b4416d82e105ca20c441c8829033e065c5a58f4f0cde2b3432285c5079e168415183e1013d345e6a0884899e71d9442e4ce58bd633563b58b5a93af275c42c8b278eca2c9a4ebc03f0082016402d805d007a275c9128ce510ba1b2466a8f7c93af339442e8cd51d9a38d44eb4ce599d233546724ce985a20b84150835b10713396546883c99ab366c4244cc986660d6c1dc88389983011438e4ca98d9232064248d9b202931ee26588491b422182625c5e310792c9e42e8b0380ba016c02c8041007a00fc0008b410d9a489255acc931da129662f0883c8f8b18c43e24a138ed220e24eec5290ab51eb642484db099a20a407388408b0f129c1f78586867f09ec754430b9d5a30ca0e6cf090f5903ae17e8a5881630c3c0558e191d5e39fc2528dfb0161001e0758fe501d60df4273803901d60cfc185876b04d62774003825303990dbe2fa87c0867f1d9448b8ab511da139c49489351756242c59380eb060a00e42fb833f04f62c0c6bc836f09f2335c36380671f76129c8168eb486df23b449080eb06de2ad219fc0eb0bee139c01c83051566245c55a88ed10fe236c4948bab12162c9c27088b1067e30244638f470e36338c5094c158c62305261dd0cf099130562b591e497cb158c4794611903a1f7c308497d8ad625f2297d2530a5d2ea61858c7a96ef23346ae88a28f8b15c43e24b3ba19a0ff259bc5ed1d49008613d885700423582035c5f71cfe01aa593c09101d63c24182809101d617dc4cf806a962b066413d82a51617335c0334b0385f21f0256dc119065d2b0e24f84990efd2af68338c0d0a0129362f280ee934f17b4077484b8d1202ac25347eb894612944d383fc8ccf04ec09b8cc10886025a30dc0130af2186a2ccc0a50d8d109e3348617040e3f42212ca2900e239521decdc91ee505b614586c681d72264476816d0e8216644258abd10fe29344948ac304f6245c1808f27055623f42048037099a109c212848307de1d943b587eb137a24d41ed80eb081e3e441c58c890cce0ef458a86f900ae126c21a8466949b0c0400a484b90fe23b45a089291aba2b0a2ccc74110fe245c476816d11fa22644258b4112522eac561890b05de16642f88a49011a36040cf8597080242ea425c765126a43ac000816d11322af43a0887f11b60b7c48b816311da00dc47e84cd125210245d58ac312160bbc13d80ed084a02641f790b68fd7258c4e38ac312511d063a080fa8ecf0fe457a47418076347c1d844c781561dfa0b6c03b0ece2264476887f006e245c26d84e102da131c26280af0e82107c46d474189c2271a263c89911da21fc01b891709b60ffc26383ef0e8224a42ed84248e8305b426383e1014a0fbc1ff889911da21fc01b891709b61f3c55e8424898f13842528099113223b443f8037122e136c2e588db02c62cda0b6c4e1149a05b42528a9b080217c4907416d8fd61d04263816d18311fae5a08a4c898f29341fd83f90e82226443f88b105b2138424f8765215e24d437d876b1682166420b8deb0fd6015c263847b10951d0652684e1098a3d0c0ab8ee1094a0fec60c80d52256024c44c887f11620b643b290af126a1bec3b584c70b323a543a087ea949b138456d8a4d1e8613140ab8ee11669293644c8abd10fe22c416c84e111da00dc48b84db1606129404c85cb149a236a581c3ff122e23b443f84db1ba52b6e56d853789c23d0c26281570a6d2b6e1ff8899157a1d94875893500022c2a565c09f09452b0e45888fd1e0a434447e461b8c2e186c23c844495130ca41ca8393001128fe02a8465243128ce50888ee816702dc059861094330e6c6fe4a0f9eea229a500c07100da152c6ff49e58a4a15724eac2fb133d270e2b48e029337019c15149958d8a) (ReplayFast.packedGroup 6 0x27648ca873704d2310a014c02713e21ff2013c079103a031c014802706121fd416b807d039e203474082b313760d9c35787f917461fb4055835f10420d447508e490c9e15fa1afc079103a031c18487f505ae2034014802705661abc5d187ed015609bc03b8815087220147d98e430f9e08fe11f86c680fb01e440e83090fea0b5c3f8807d0fda1e7c03c881d06121fd416b80c70052009c35782b280fb01e440e83090fea0b5c1af8821101a02ac1818077102a01f421c880509c6031462a8fb30efe386a21cc0791b3e20721afc35f104a02444048079103a00ac7d8880d17b620121afc3090fea01e440e8029004e20b2184c80d00f220741af8079103a0c243f882e1151a2002184c077102a0c242f484390fda0bdc3e04439861201e440e82e300f2137c40e4309902201dc40a8f7f00f2207440085dd0d960c2452b87ec861301e440e80cb010328f4402407d80ee17b440a4079900201e44028027005620342668081104a0244404848f00fa12ba040c079100a203426680270056057a03cc76500f2204441086cd00ee000440a4079901a01e404082f50ffa01dc40a86590fda1b3c3f88801004a009c26d841e810302043fa42ad8ebe2d6a040c07905a201dc40a8029004e0c043fe8b87055a1fe203cc0771b96205203bc08106121b7c3fa82ef010201dc402807913d90c2603b8805010201e418485cf16b50c2603b8805010201e479e8563184620420fcc7510e9e408425f4081903a031c04086ab1002175c79e4081903a031c03c8077100a07e441284cf0fda10e425b88190ace02042d588170fe20c243fa807900ee20140148027056609c41ac87f8902f031c2ec8f3c8b572ab46ee84be810301dc40285ab0fe20b6c04087f48b5701dc4028079096e20642b380c70b5603c40d78f3c8873133c3f6881d03f2209403b88050ffa10e416882d705c21fd43f880cb04f60a1c4068a5f18a212fc4aa88011042175c26c8ff68873207421c880c899f20740fc8825099e1e7e5d1880c896f199425b44cf81be0b7417182e50fea1ff450587f0896f2f043cf875086b30d1413e87c315f612fa0fcc8010bae298c40081db89b2203203cc1db103a01e43b488210d9212da078c19d05fa09ac2f98e93040207e41ac8fcb222e29a401c80f10f1d0d6617e85f3033a09ac1008e9306b226bc2b68fb9013e00e203cc1db103a133c3fe81db103a01e43fa82d7018e00a401588290d5616c203cc81710421d6c0ed8825103a20bc3f885d900f2204413d802b1612299c40c482f901a01dc40280791022205c41088310fda41d404c81db105e2074012802709ba03a2418d07505d639f4914809e905f1ff440e82d105c60b843f687f11cfa41d404f856d173901e60ed881d018e00a40158078905b0dc4740482983b641b440e481783b62074364871900ee2014414881689bf09ec0128027033a41d4415880101321fb426f80e890531ff440e82e305ae1fb43fa82871ace1d2c3b6481783b62074267906c896f203425b84cf8bae200225bc1db103a0d7c80a44398dd60d7e26c880083b71d7c41286d703b62044014802b0b16174c40041dd87c62bd20edc1db0dae07720edc1db03bb1d7c41241db80ee201427081db0dea27320edc077100a1384014802713de293c16883010fea391c3fe407780ee202424786dd004e00ac25b807d8a4a203203cc5d10b1501de0488825101a14b436e8027005612d4266880080bb09ec0de8c1d05d63dfc5c78fb70545016e65d87171211016610a820d0226042421c8056808301b40378a891b5d00fe3b4835e807b1d94483402180f220a4010884100b2016c01f805d007a01040ed8b2d00ee21245d5883c80ef01dc42c8e7f108901e6010884100f201f40ee884880430084416807710b20c1403b8859004220b41eac5f713dd076e0ed8739004220b403b88590bde31ec4e941dd83ba3da20edc86100ee21646ba807710b20084182882c80ef2124010882d00f201f403b81dd099e1b243658f6910ba2134414819d01561fda03bc83d09b2076c010882d00ee01e442083d50d921b2c42e884d033a1a247d98829150e1fde34484a707f60fe47098fe887ab20f426c83d4899f133c1ea46b38802129a2afc4010b490f76086805687ab076c37541dd8a4a14b440b41db9092366c0ed883905ae20c40ee886105c620a41ea8841050e215c1ce8fab1acd0f560ee8817109201e403e89e4879f1c3439f41dd83b620e416b883105c620a4424807900fa07742ae43b98d52268a0eec5230a5a37320edc849004220b46cd81db03ba20c416e8829107a0f3c42e8ff70772177405383591f9621321e7c76306b6259c4f041dd83b61ce440b88491b3600844168cb304f6282c1c68bbf10ba141c2af41db804220b413582d103b620a416e883103ba21442f6838b80722b3a0eec021105a0b440ed882905ba20c40ee885d1092366c371805d00b60164020803d007e157c2838845134e1f04568922483bb09ac555835b0ed22a841ee838b1f29076e430884903b620c40ee885d01562aaa0eec83d1b360f3c02983b903b90f3e13d8021186620b20edc8611092076c010882d107a366c16882ab079e3d241ea885d03ba17741dc884d033a3c8a1eac26b0ed22a841ee8f9902d2059c24687f714761aca1e7c8611092076c1558021105a)))) (q (q (ReplayFast.packedGroup 6 0x20745da8c3d0412083c077805704da0024231845b1049207600f83e5069a3f1408c845f102200d41758091109e135c7c6839321d211ec238876d167203bc11a4817803e0f941a68fc5199a046226bc38105d231dc1664035803e0f941a68fc5023209f44cb8034878b063c0754035806a007c1f2834d1f8a046413e866701de1b1c6668183176a0e0c1e183c51946002201ac01f07ca0d347e2811908be204404890350a4609f4333881700e2083c5da8b99106e091c3638975199a05e42ba907d105e0b4418882a701de07ec04c8035103a20c441a84d70ba23e9a26bc87709ae23d241ac87509ae23ca418c09116ad207660f887b11f222b405c80e8902f09f404883f51b5d204613e80911fd602ac0a282a719c605d46d7445f803e0d347d98ca1003e0f941a68fc50232083c5da8247070614ec333883704fa2a2413e86c7199a05e42ba831101de389a1f2c01f069a09f40488bd7094e128403380ab080205fc0c181790aea03bc1f284bb194214ec01c845f176a2a241c1824703f63c6a22fd07d200209f4199834505360b2c10243e5803e1fa41a6cf090a2613dc1a691f31e3a019a00fc27d003e1b1a117c8171265007e40885230ae615b41f2881d094e128405584cb003e117c11783931e6220d2117c3e5045d117e495892501222d94499401f8ada41f42b980912002007c1998345040b20bc022871e803f0f9440e84a10996129c05583eb0ada41f42b980912082204429180132002081400f8219176a0d9c22f883112460f3c4944831963a331222fc091208240ea00fc4a70a02007c25084cb0156346c077809104fa345422f83830f1e26a47fd906088bf02443b6883108be093c6c8483184c23c02102c3e5103a15cc07788110122199c1028bb5045e01c41c18255048e1db48ce422f99421fa2102c0ef045e08a4102800910be209623f869e903b15b4408801304fa199c04885051e12144c27b834d23e638a45aa80ab04563a5c40e82fd222e4972408c27d0cce20444188821104920c613e90b124820d3400492351511209613e80910a0a3c241a68145103a0bac63c481da0fa20e44988e79112e3b3c43e481184fa40c413e881d09f6208404885130a0a20941f68573106230cc4088839a0fa400466048359e223fea418c57320fa4004660882fa0fa24c446c882d915e247c414cbb3124d209613e83e90d8d20862b686c6903b09f4410466780da045c3338013103a09f48f181590a0620861f586c6903b199c91684430aee36f4784820d215208ec1df4819872a478a40bc93122be3b22408c9311cf244f2333c1170cce45ac048828b1c0e0e14408820d069a0102333c811051605640ab90070cce36f2408c28b00de34b40ac811706620fd46fe480f9e7628322a0c541101e204440a4667822e0cac703843b03ea199c02b4811902218c44b690e1222920460098541101e045c036827d23c5150608b806d12ea1504784916b1b7a056440884a7102a10dc2218057043204dc1df481592ea2bd46fe481187f22bd47e24541822e15041fc828b15ea3af47034541822e45940ac85f10a81203e08b8395070a056427e880f22d51506037922f0a8215b4696480f8a2647cc0cf8e9716da127c2008de10b4920362b6856f15b5202610a8de4900b0464280480199de3a5410681191c511ff648988f91e26149404889068ff3234435c890c8feb23fc5dc88cc8fe729cc46547f1920623fc46f8bc3099a102458788708fdb0a7c14d82008fb32f9447a479f8ac62bc2308c76f0b5502ce3ba85aa804300843084025804a0084059415d804a00840ae408b8042022a041c02101050fce010802507e506ce010802503651e2e010802522f51e1e01280210fb10d0e0108342892b009424a437b804a00841bd4781804200946a4476f804a1dba3bec0250042254a3bdc02500421e2a3bac021004a1e1a394c02500421dea021c02100851c1601087808d9f00843ba45ab80421df226fc8cf0e52232a267c5d310ed12de7ee88aa895f17c421cca491b01108e2658eaf19610f4673d8d6d111d0e7e49e8bf8871f05cc00982cb058e05546f6841514350d7e0a88ee483d70b2c50282c683cb054c73741db936e1ecc1cf80d682cb440c46141079d5a09ec2e690b5101e07ac0f282a881f3187423b845880b7016c80940779d5a01da040c167019203e203cc7630362041a014c76301220bfc1a2827d13d20e1c0148c9302ce04740078077813e0a8a014c345125d009e38287f2804b01e440e802910421b2401387fd00ee2054400802500d21fc42f1816500f220744008077102a009401387fd00d21fc42f1802910421b2416882e505b61fb43fa827b14ca34947d18fb3010105960ed86ec827b067c56185a680570e3c0044025804a2004015880c820f2abc004402b902201e45ba881c804b200403c881d00ee2054012802b0ad217942d083ef101a1364083866f027a120c211413d80ee20542b485e50b420fe437780270ffa04f434d869f06be0f4402b8ead16dd041e21c8077102a15a42f285a107f235fc01387fd027a065c6c08165020d04f603b88150dde009c7a487fc820f028c083813c887301dc40a85690bca168424f8499095e200421c880c895f0b443bf443980f2207426c8029141a20821afc077102a1794184c56923d901f63b486ef0bca) (q (ReplayFast.packedGroup 6 0x200c71887db897a025a3ebc8f90fa71ff43c440858072021412c8b488f833884461425987f207ee75687ce810b12bc1d285cf0062452c17e88d7033a06143488ce1118622b41b482d10d4e34ac12c808503f51ea601888d7030a1a4467087a911851a460568401135d06161fd8184895f12bc303813d060a0dbc71544af8b9e26fc2578691000e02443af84e709c2173c5a090f90f822234432888911163dd444047c18e6e191c3df85db10da237c7ba889e8f7f21dc4818f7511511a4625783a50996138427386910b9e1ab45a087370c8e14b46b282ef1d261bea323c64711c11cde46e85db11e91bee177827b16823a7405786ad0d4e14b42584691910a22344448b410a5a1834448888116ca3c548ee44af968212bc470888d0c8f176c48744af8c8e0fe42e78701060e293c5a08c07000e1bec3b583fb05a21aa425784010b2e338451b8691015e37ac508910c895f173c37d876b180e293c38083071d5a2d0400382d1095e02b4251908d025e065c04b80af0d231a4439b879d90ce227c44e8d6b11011cde35786a705662f8c90e46918d5e1a9c50b82b11151191e2e7845f894a2a6c21cc40108710e9601889310c8e249c1d291df0b9e249c3488607136a117a1d2c0311262191c493869109c2139c47588fb22ae21f42ed88970e6e0e94457473798d223ec48a86a9034e24d47f18a11218a1ba61418a67239d1b96300916c8d23247c2e988ea8c8f00c44988647123e23ac2f0837d112d191e0188b411261117e5d483b3980e0cd20bcc0510c8e08c44d7413d833a3a341828b49093a1c1a018c6a70d921b2c0bc891f11d600c42e786e50bc6175c44b8927033a18043778d7f169222bc524806907f202b446c8ead0f5e33841538039118a0ccc1b483b304b207ec0d18ad8806305e43648915027a21f401888af11d6136416e86f0827b1b240bc8031115e1b2c48f80ab027a0b4416d845f0e0d04f60bc86c911d6282448a403182f21b24475891509b21b2c48f813d0062236437480ab20ea1a42374c8d9122a136472f46919552225a31fc0ab05da138c3bf46018be611f617587c0806309ec36488eb122a1364365891f09d60ba4692868b07f618fc83a86ef0c0200c423e86ad18aa4392345cf6f201518fe36489150d9202ac365891f080209ec1748d25149229c423e460184f60ba46928a490f5a41d419f8f710c023d2425386ef08ba42e40e4407380a2014c25384a5026a13a47a782ff00e63ab451380f48c030fec1fc8f4900ae3ab49154541873a28d226bc0ad1ebd11f643e84dd1ff5117e0ce8896877315ac89b85a682f305e41aec42b05810d0e54a866f1a6a0022160c689069a0ee211cc6a71371088e3ae89c90e6214744ec41798d9605e428e8e130a0a04f42758ee9124235344f886cb121a04f435686a708be09f43ce417993e21b2c11c88a702f23ecc43a88d105c60b043e9813d0d9228ec3198ee9024a246c4868921085a058c1ae837106260ed41db8223068508e636582c11dd2248451d80ad121a129c1ae859317fd05e609e84eb0d9634f436588f3058204f427584d704fa0d440bc8ffd121a21d450783511d562aac36883811ece18fc7318cad1d4105e626b82c1027a10ac1a8873304fa1b2c47984eb0d5a192c3248a3b0eb62b5434786911de602b449089370a92338411c88750ff2229c1758d5b0afe01840bc8a89090211f41ff8ae91231135e79586e309ae1d6c81244d78d960b0425d88bd0d4e1aa439f8ae321922aac45344bb815a28ea11cc0ab094e0a9c8268e59047211ce00981a088bf1b2c761435d827a1b2c45e86a700162342160c13d09d61b2c16089791a990b06365873506b6234452588bd0d4e25e482e413d8d9610ac35786a9027a0b041ae80910a2a436428083330202117c4908a4b06b622f4864831688bf14541dcd18107f60ee21aec2c1027a1b2c215890106ba0ee634484a7015a10046c085a7033e0a7c02b87370d2a119a1aec13d05821b2c480868908e50b0609e86cb058224041a6c6890dd10b06321842b0a2a140427d852301221b2c353892106ba28ec4688111153222f209ec6c9121210ac09e82c10d921b2c48f8631125a1abc354834d0c02292432280ad1a360fe42cf8ead19c20a9c462833306290d36371809107724472160c13d01221b24365891f0dc612ec26b8f0908be3f8c0cf834d23ca03bc2b6856f0b52140c86782c089af13ec25dc13d0a46117e3718091223a1a9c354873e827b1b8c048911d0d921b2c48f83670976117c09e84d7218a434c1748d250a82144c784819f201515062a090bd1a8d15065268d8089af007c2a091670ad643ec3df8008827b0d9c09e84fb1e12067c345840123c904f61b390c521a60ba427d8ee31e12351c09e44bb84fa09ec869445f81221b24365891f0dc644745248053015a346c1fc859f1d5a33847af90c487cb046455e434d8ad24792117c56d0ade027a102c283103200220c2c6450b5100d63f287d70caa1f6a00fc01f04fa0244291834d07ca3f1408c80351d2a0d1418f83fb08be06145ff831d04fa05e416782c714ca382425d884e830b41f41999001045e06142ba8204845f41c483e818f053e128c11784cb127e1baa22fc3e5003e0d347e2811904fa3e2201ac817003e0f941a68fc50232117c408884f006a135c088866705d6) (ReplayFast.packedGroup 6 0x235c3f288ad04cb09ec0a24123806210ac13284ad0582048c0558dd5120e0c5c1cac8ad12263ba44f884af12650d7e1818f3e862f0c5c5e7412384ca005c018812311f208742628f8b002e0994018812311f2087421584ad05823e4a10ec5b91ded048e13284ab1962048c25584ad04ca005c018821d04fa0d441af8db309de33f41cb9193145d0d7e0188265115a12ac43d86ad0fa508760188265085612b410e890702461a9c5cd891286bb019c251421d8a2a451a091c4ab0062099443d842b095a0b0400b80af017222b413d8db31efe0b3c16582e911ae08741ae835f02a2048c81e8dd486bf1b1c2ba857300ce025a091c15106be047c091805309610d76018826504f610ac25682c1002e0d44714839509de398c7958b610a3a147c1ae811d096113be28a919917fe263c2ba857307c9087621584ad0582005c2bf824d043a0d4472484ef18862d82277c209134a019a10ec27b131e1b1c2ba821c895b099400b82b18bca41f2132c5eb002f099415884ad002e1c041838301149e07541d9401784ca0ac4256801509ce138418082ef03aa2c140488016895b2d0413242918d8e3ab41488942884701c4036926c85771fe443a42b18eca099640189f1056200c413285750ae6019c362842b10060b0446b82bb062e108c25684b190f6019c70982a7034210f428289130ffa32c45a744ad8a3a3d6a211c42b10060b041328317056215d42b980670c7206646218f5a862f15cc2ba86c505da030c7a68994857700c446b85750ae6019c362842b05821ab435482bb0ffa0c5c46183511c9241342bf8d5b065e2b6c39a810109590c5e01887fd115a15d42b980670d8a10ac16086ad0d52108c0808317054e41346ad873521b212b628284ef120d0c5e01888ad06d21abc3548333062d108e01887fd11f215d42b980670d8a1ab43538097015e12b4709851d084612c2256c0af0d4e301416889ba857700c445688d711f215c42ba857300ce1b1443d82bb012e036c0aa8dfd0f810aee01888d70aea15cc03382bb11860d440868e49180a0c440cc8c4300ae3be439a42bb80622742158c2650aea15cc033842b10060b04018891313e2235c15884a70946138c43d83fd0b26058c029873514960ccc46182bb115a0da47a242bb8ae615d436280d1012e12b408f8d8f21cd0ac62ba857300ce1b1428e85150a3e310c7098c05054e08ac0cc82b10622034404b84ad023e3a8454482bb0826438a256c5750ae60344362815102a60b3c2e084c885633ad47214265900600c43638ead095a099414b85c911f2393c0cc8c4305611726255803110061b1c13d84ad0ffa099414b8ead0d5a1a9c1588c4303323b7c80c89c08563384c15884a6895b3ab4215851d07ee129c2508551015635ea132c6c71d5a09942e483ff082200c447c86ad0d4e1ff480c84ac84cb200c709826505521b1c01881a30d5a1e5446b82ff05fa1f5a3cac2d104f622b413e8c311185099601886c704f622b413e88c31d5a10ac40182c1015621ec40888f904ca1e52408c4110aa212747c94265815a015c3638291015600c435682650faf21ec13d88ad1c9e32c43eb4803a0fa15a436380310ad210ac35686a71d5a2b041fc841111f20ffc2d2828f052e1dfc26587fd09591f9601888f90d5229e448944af9c8a235a1aecc430e563a7a0e9c9330d4e1aa439a8a4b06b63162010c1d306ba0082217c54b00123f6c3a943a597fa239a0e9c02100621d940e982af9dd224ca0e9c0210eca00c448e81d31ae2225212cceb91225074e01880210eca09640e982af06a2230c01888d706da23e43548a1112250abe01880210eca096446b81d3123a173c15780ab0606413415488e90d8a3ab40cc85d3188624943f482b195aa0f842e242af806223e42e7887b11d2174c492805d115a1ae4489425993e200820e9c03100421d9448e8ee9204a23a42f085d3112a249479580211f6200e40188ee90b9e10ac35487690352235c0e98a731159074e60e8f7f00ba034c175921f15f106a648985230a522bbc48341a58ff2229a010c5cf074a1b34010907d034a229c0d4830513a627bc4cf84cb1d9621d4366890d20fa1ab40e98ed912d106a683e81a9034a173c0eac6cd114e1abc35486cd06020c1c43a88d103a623cc5ad875f12420b44270837113cd074e48687f91eea001c0488900835300544d441a5a0fa173c17789ef1d9606945b889a8834b1b342e788e305de27bc042c6cd121a1aa41be8c691be224644908fd714222d945d583672192246c38d89008043173c010847d095e0084018889511d2176c5f989248043021401080bd81560c0c0ce8706804300c425788e90b9e22542ed89250ad2008405dc5a107f21072039d219232a3f9c2464021810a173c01884af11d222541d285db124a15a48f681d30dde015c01d859f0c62346c4958907086210bc0108b871185008662a88f90156129c09a88ad00420de41b4911d11ae1d8c039402181561abc353802105a2075407a80af056d008635786a7055e0ac40d281a9017602f401041d391d222542ed89250dde02ac45686af0d4e338438388c305a20bfc46b836906720abc0e98822810b00c425785cf010a225447485db124a1bbc2b491ed00ae02b412c8abb0e0e0fe4845831084b3065c12c86ef0ad247b402b80ad08be129c09784e91c9e))) (q (q (ReplayFast.packedGroup 6 0x2ec7f280d5912e1b3444740bb803e138401680170be242ac4f7800709c20aac84c8291112222142b5837115fe224a016c2ab03b2074c00f80170d56073c01680bb0d9a035446885f124ee13844f7845f0522165c362840112b6125c60c40d58d5a172c42182c110ea3b2c70a88e281771aac46c892711d638442e588fa805b07641558cc703a6007c00b802101760b541d6875f058206b415581cf0d5a1aac3538e230b62194c1ff89930ea20564016913f0d9a48ea016c4e10a6e00b42628055205a03547708ad303150b5616081ad0d5e29fc00340bb802e007c0ec82ab198e1abc35385f101761384603845f000e37ac1b88dc28177007c00b81d303b20aac2f880bb198e1abc356913f05aa15b42b7835b000e29fc15581ad1dea183447a435b875a073c1ad8bfb046a19c450c8ff0846b1d7c4c987ab08e208d21adc2ab198e1abc09383691cb90b5600f8017039e0eb42f8842b17ae0b543af841b1582107216ac01f000e0dc400b82ab03b2331c3578e5c8177007c16a856b0c6217c405d42d583b20aac66381d3003e005c35782c1035a309c53f83671306001a160c9190d9a249a0ecc01f03a60abc0ec42b18a821d243a58480855f139c18384c683b3139c18380ab133e1d0425184a508c207647a482af1b550766055874109ce128c25284611d6a1b1c13e8307133e39fc0ec85211dde0abe09a90d4851b00ec1d8425989a23592111c8df0a4a23820e9c765003d048e3ae822313ee147c55c40ef815a28ec39a40318156310c395835e803f03bc83e89f10246074c14680ef20fa007c39a8a3b015a164c253401f806224cc46b80ef20fa007c48386a706a20962146c0ef1dd241f20e9c0ef20fa3ba401880ef20fa244c28e8e130a0a235c09186c5003e241c21589330352074c43d8163196e15620e9c1451c8a22b2091cbcf006203bc83e801f072a241a077c03111d200c40e988ad0246067444a8017124a03bc0d6828d10f60b640c3802116010a3601886ad1d5e23a426584e311f21ff45ac41238062074c45680ef002e249414683fb07f223a475682af01563d7c67088d71186048c6eb88f8855f00c443d828d07f23ab41fd842b0582074c1578031122624c43488f5f0f510abe14683f91d5a4222146c0ef094e02b42008a490b4d074e0188017003e03bc0e9821d122609ec483892507f60fe44748bab11f22f3c2a690890802034423e84a3054e338404b812d023e01b45f087b683a7074c077821d843a129a0e9c597179d03be21582c10062007c00b80ef03a60a34532887b04f6423428289130a4211942d385a908023ee42c79075054e0ba446b902d02c6132c2b7856d09d2034404b831d059e07240388ae115e62d1a146c1d301de10ac1608031003e241c00b8925122623a410e84a5051a138c5d588f8851b06740cb819f04f60aac2748bcf0ada16542c880d1012e3a7409782e900ae117451f876d04722b842a08b4716ce0b3c3a38e82847301c43388eb6843b10045e741d3806223a401888ad002e249435681d308123bfc44a80bd189221ea0ecc0550519074e01888ad01de10ac160801f002e249401088f918aa21ec0e98239112a0b640d6803703b230b42b586310b4d0766215801701de00c462a887b112a0b0400f8925004207640c382af0d8a169c232821d0a410abe0c386ab211a1484232845d0b4e10047dc82a707960f343d386a083b300dc0d682d90042076210eca9b015a3d24018892b0856005c4928021054e422c3628ac10b4e16941ff84b90d061a3c3a7821c8473067417e8707015a10042d384650a410876584893283a700c407788f918aa074c232821d033a30e210ec031115a21ec46b82d5002e24940108895062206b401b821d080230b47dc421d8062005c4928bd70439074e077803103a624ac2b5842b17ae18c41dc41d38062235c0778c55115a074c44a83110062005c49285fb08560b0400f852100a202b4097813b1ee240a410ec81b1185074e077842b0582007c0ce8521211a1b142f985a481df00c400b89250d4e0fbc1fd83f90932127c56188e905a203bc670908b1186235c20e81d3115a048c47c8fc9015e26ea0e9c0310ade23a4176907510f622540e9889b11f1074e0188017124a008420484d51849048e706881b10f602f444a40ef87f23ab42cb86c6803f00c400b8925085603bc091907d003e145c784819f043a074c2818a49033e008401886ab0b5236040ca88e907f2126486784931f9223e210ec0911266195460a892a83a7148c0188091047224ca00fc12320fa00c40488933002e03bc492842b09f6148c00f90df0ad618c482f401f89f6382c00f856b0c75048e21585150246292c7058a3a824700c4215851509f6148c04889330d4e230c091873506b641ea091c6330062145421584fb0a460244499801721be249200bc0170bd6048c00b842b056208740e98ead1582154483e849907ee384c5b041d38562426c018801703a61f3c363907d118227c4157838f0bda43fa157c031085606a4157438f8d8e15c449585bb0ae61f3c83e909b0d4e034416783671dd20f3c4994317831e18e2158c1d309d2048a0e9c123002e139c15880170062048c27384e30ffa10ac16083170bda3ba479589f116c21a3c0e9836106a20bb413d8a65071e068218bc0310a3a384c77489f11266) (ReplayFast.packedGroup 6 0xf3452a8938879b199c7478dbf131218dc106919f174e186456d8d852341088e291822319d617ac09542238bd6243c111890f0a46159c53e89108447173c47880910a461d3c329849304450c3e2d9830f07bd0d6617f874c841734ec69b88c683fb103463041e58a3a310c28a820b0c35062617b80c30595052e3c6877a828f051c0a780fc827b07f411881fe809f0c043b089e90f860d640f28fa8804b1544012845f0aa200943e388df0b1e240c1e680df009e23bc02f90771c2a228a027c5cb004b163c481813d120215443af858d11fe0f3444587cd119a237c25788a3144209ec17784cb09de21c401284e111dd009636e8409006e058c16f8563009e107c20283f10296062401244ef879a0a32257c4af024e163c48183cd09dd12be46f858f120615443af83cd11160c4c6108537097e12b447788a324de12bc53a88708b1f04f44808765172a24222c6c13d079a222c48085e111bd154601e88fe8a9b0de46134533825a2d7220dc2f5140e0e0455a86d0807b1b8c20d803d1dad106e1e6841b0e8221c220dc007027a2404371803d12121b3400089030dae106c09383cd11161f342a688cd1532202c0d589fd0a6214cc287851101651536003813d12021b8c01e89090d9a000448186d7079a222c2ea87cd0ed6172c50e88df11de33ac26580370812022e52083f10115106e371803d121204f448086cd079a106c3b587a110e200042e5834511de15344518381142514be36691b08837001c371803d121204f448086cd079a0004481852f120a1e5c46680070dc600f4484813d12021b3400089030a5e24141e6841b01f621c2297c3cd111604f4480865522d201d4451441b84fa04f448086e3007a2424366800700020f3466b879702da337c45180670d72257c47743cd879a3cd443843cd86fa154446f83cd0a0a04f448089030ac6174c20d89090d9a14bc31c818718de129a297c90301be00e418288df0aa243bc47784090dba04f448085d30bee35e4033852f16f5154606f83cd0a0a0df42a888ef005b3a1c0168c188aa30df4451841b121237c42a6c4ab19d61fc43fa452f8346162a1e6d0ef185e0c142fb876b0ebe3f944cf88ff119a33ac2658b4f10e104f61e6813d0ed623320afc3ff02bd04f61e6813d0ebe001a09ec5f1027a48341d6873908363b5c09e85f111fe28cc4ea900e827b2d0409e44b18ad2166209ec13d10e10a3e057841e827b240c1d6841b0e7217c447f8163027a222c16f89090962228c80787f511de13844f7852f0d8a3ab41478d988a5f04f444581ad0dae0b7c15a80af14ce13142da89048963222c1778a4f04f63a4c74e84cb11be02bc902413d8bea106c39c8ed7075a04f417c89ef11de23fc6758a1106ce409c1418a67120a32ac5b28902827b181c01c813d22d90f36371803d0a9a21c429784b1079a242461187f511dd15362f88a848a5f39ac45144b1879a23343b28909096214dc47f852f10e2302412c88a28a6f049c5fd86210e9d14be2f884e7180d12c625885690bce14bc4fa44ef9036222a258c90304b217c425884bf0a8a19cc5b491b8896317c460388a311be12bc6f8888a895f23bc93784e710e112b61cb875108fe46ec7a8815702a62f5222fc77910e1106e371803c879b17c437e830d10e20eb45bb83cd1206325c44588df24de2d6c47743cd8bce27aa1e5c27d0f710ee6038806d0a950e3e22b8eb30ea10dbe377918086b715a47b285a2856324c469784ec850b0de4076c2d9184d01f6321807c8183058c16f841f018203b212cc75f1cd507663668bab1201074e438852510e503a612c8d6501cb1334436402d9f3637aa010c8eb0d9a238a00fc9150d9a243200bc017003e074c0ec802d00420234177827b01ca21f4475891509b60a142e590ef0d8e236406a8ec5152200dc16f8099015e03a2142c8eb10fa245426d82c10d5a3b2c1428fe316b10a16475887d122a136c04882b081cb074c010802d011a007c00b81d90d9a238c366887504f60bbc1608285000e243426d835b1d96172c87786c71d8a234406a8a910132058c01b80e486b71ab4824428590ea0bbc16086ad01221d7c48689ed09b639dc765408d914e1b344574021805a007c00b8021011a22a444f88a5050a024485588a309c20a465d588a0850b210c45285f1000e0a1445084e113de117c14883fb0b2e15ac20088ab19c228dc57f42858d561aa4508849317560d9c51b865511461c6c45541eb850a07aa046cb8901190b5691c89fe811b007c177801f06de0232158c6ad124e23ac47d8bad16b102369148017014a166474e9101011a165c808408d83b2005c00f82d5014a3a744279101015e16642b5841906b6132c0e9842b094e163404686f91dda43e409d8f0900ae1174158800719d60ee41c788f10e06243a1c7c017003e076416a835b0b32029474e9101094e14147768f090b1a0e3a1dcc4cb11ba2bb446f438f89960e3a158c76105623bc416383958662092c8f1438fa1f226f43af800719d61bec822435b8e0248a42c7859885ab138417789b5057748a40a1c0a501a23a7205dc06702863802016c02d03a6007c05d8c691086035205dc02d03b2074c00f801701760aec01c86e5112e22444428889111a221c30680071756024444542bb85563b2c06a8df1000e2c1436682ba817700b40e9801f09c2)) (q (ReplayFast.packedGroup 6 0x2dc05945958b2614142c8802c8b2731a43b288af0b2643bc07645938b22219c2c984db113d164e2c88867169e22722c8cf3501f5163e3b288ae8b1b09ec4c7456587f6212a2abcf871559154600b84ec8a8f454c4aa453787360e6400486710c66255423b861906361cc227cc0910c66199480481f9001215dc5638cca89df2d4c33589f5221611ec2a044e58b363902257c22f1f7112b6053822f135d0bee11384e705f6273223ccbab1191117e1ba8afe884f385448c441da47e362220dc5750ae6027c62643498c2e35bc35041f585ea0e0420d82c9058e0d2476881f516ba0722066c75f13b603347f84405903621aa1f8c75f072330840d884bf0ac900ae209841120721d541c8802a866b104c88f84c885031d7c2568e50848314a467641e98ed629ea08dcc6504821df207bc1b5101100f6475803d01ee13840f4811b0b960cd201ec11b115e00f448f8281124e158c47d905b023603dc598411b922a07a449a83f101ee21f408d84db11d50fc685990231daa0ece14184f90cce335c28b8f0913123704644820d023218645ae844100110a3e5bd898c8237046c47d828f034603dc43e84e103d2271c6c9889711d623641408927007a247c2ea90630b160ffc20e84c4851f046c47d84e1138e364c44b88d901ee21f447580370766148c14789b0876707a41409063126a1cfc1b387b282370a04493803d123e23ac2e981e9126a12ac8ab90630766068c08d43b39c9626da140c28116e222ba140c5eb055626fc2f580f703d20ecc2708b048263426c03340f79e6a07a407d82fb007a39fc13d80ab14ca25cc0b988570f6623ec1b38f0e807b210c01e81e9126a3f8c1578b0501ee249c374803d03d2210c47d8fe311b224d436c813081ef210c15781e9007a2c1447d8fe311b224d436c856917fe04c201ec28119ca0a0401e85f10ad22a5427083b31b1610442cc403d8502101448a81e9126a139432c8963115e236407b8e45007903de32c868d09ca258c2f88569152a00ec6478d8b24b2297407b4281880a225c2f8891511d607a449a89270bb60fc42728a810f220bec46c88af1abe391449689090ad618c45238281191e109c00443f18be233542f883f1083f17c42ab441d815e481a202c5f1243631a41f882f913dd0fc627083b2878741d474e430d849631b2156c173039108d61cb8d2883d337c41f8875f046a0ab464889f51aea07a41e18ca2855b0ab43af89270dfa26f41868d94846b0fc448a88eb055a23ec2668091004a123c5d690e50cd632441dc823487e3245447582ad11f613340488025091e2eb42f590e4855b1d7c85283f1080a19c43398009097e1d4c4c0839b024e0ab42fb9092880b42941f889270ebe264c0d887510cfe12fc2a08247233a17dc53743f18ebe17ac3358a25079a264c0d88547097243b21e6c75f13e909fe036839b23c5088e2b68bd683a715b41f185a0825709fc74540ed8002101404a852306021dac6178d4310861e8420f89a9085e103c36f81ad1abe001c048804f024e09c461a86530eaa0d9c07681d310dd000604a85230cf233ac00380010c6230542b582231b5a1072000cfd7079a1b34000873919d60254291812b137d0f3639c8ceb012a148c3b583cc812b01940a5875f19d501ae0968ed080cb0fc40ea845f012217dc03283f118ae025409384df0a460c1403580391e1245b423c8cdf169a45ac8638115230511e60488007080a2594597445f812a049c1f887fb0122137c003841f03aa12ba1f8c3f108be10145b891c488bf137c0488007012a049c1b68b7120d10fc617c8719012217dc26f8007012a049c1b6852300ca00e490f83f11b8231c4629845f0d8a15ac2bb90c71566346c03383650315117e6e081270122001c3638599088646b468243f1880a024400383f106fa3f821f8c09115fe001a04ac091000e052c291866707e2101422f8bff012a1a1c4ea84ef0a6e2c34919817f08f2140c27d81190a0a15b450f8fd68a6f148c0a583f1012a117c34389d509de199c3378bff05de2a42277c667109e380428184791979025622f8bff02960fc433384ef0a6e1bcc37a868f012a17ac2528a91075e463a29bc45f05de117c4ea83f109de2ffc380853702fe07aa29bc5230a6e13f4281916b08ae126c8f945378506213c08c85731d3913be5ff8283080a199c04880070a4617dc17c8065246600e4277884f161a0b240bf831d064a046440692411aaa3f5a277c50322d611b4373445f8122001c22f8fe103ab17ac0ea801488bf024400384df0ff60dc41f88aff08090fc633385231d1e262402a919f1001052e29183f1080a29f4675814b079a049a0a5c14b21f2117c617841e88bf148c1f8840514fa315c3fd84df000e052c169845f095f206c7f0445f98ba068c1a543f18a4612bc67583f1024e117c3fd84df185e107c648881b085d12be22f87fb0296137c048800706e21bf483481d596820754000445f829643e2217c90f07be23d220fc88d07be2222202c91111ee0f7e2968525000e02440124223974e299a0a5c14b000e088c2968ceb0a4617ac2fb85f111ea04ac44488f3079a23dc8b48ff88297088c38c85230122009438485250a0e17c453e8ecb198103060a580c08447173c29182230bd617c41ef83f18ea61d3c1cd8671085d0f7e487890d0ac623c436e852319d6) (ReplayFast.packedGroup 6 0x25462980450e32001c012870f0e762954878898a87df0b545ff828319ae2dc42bc88270f2e257c7dd854908323a541f7802f2466262421a848b09010fbe14189ff079b0c7404b42d592d6001c5b885f105aa24444878a4f09c202545b242d58c02107c00380250a5217c44ea8b710e1e0a0c62982ef1d263a7405d884f05460d3c74a8a4907f6129c22e873b0e7e194c1b3869f05aa090c8f141f58ed607d2140c397079a0a021becc8500ad082e2bb8609021a0cba0e0c127118502ce200837c80bb001c4994049886210b4308402580ba1aa4012890711fe16944668049015602ca024c1c112120fbc621851d1c261a24480805d004a241c26e820b04fa3924151819905a2012226ec1c11dd224221f7c1c1121201741f78a4b1dd2082a1f7c1c11212017477486331f410df625387f707f6167c8c043219a5209f44bd86310b26185402c8ba0836f18c453841818c6215ac30b86151b0a3f0205bc5790f750176012890711fe1694466805d10e2137417183ef0dd61bc40c0890880bb06dc45c827d004a241c2d288cd00ba0d4432785e10abe240202ec5a50b2e01748078909210606dc45c827d1f6631542308e950bc20c8202ec025120e1694466805d11160b842c782ed036e22e405b856523cd02de02e888b0b4a23340128599120d01760128907016e0df42da819d120206dc45c8351004a241c36580b700b916d60db88b904fa20aa0dbc025120e169446681b705ae0b8417188a3111621c42da827b105516d6012890711fe06742e0405da02a2c742e7805d120506de012890711fe36c40db4599808e24021a6c2ed04f6384c64c8e52836f009448386eb036e242401289070de2060601289070d9624041a685cf0302222c0ce8e0308021fda2aac36d018e155454c41b78b4a23342cb836d004a241c47f80c7036e0ce4736873e8b2f16d42cc45858802165c2c245e7a1222a9a2dac5b51202179c70985eb07871a241fd86b2845f15bc2b4822f01860bb41e145eb8b6a24042f38e130c9a0d8c012890711fe169446685eb10e213741718025120e1bc42e78d808bd716d448085e70aca384a2f3cbc912151786055904c8bbf15d466d45c98ada1afa29bc6650eb614dc3a8415f815e057a2e0c90116ea237a2dac8df11fe00945ba89068b670d1413e82a705460bf40d045b18af215dc309847708ea30ec71440798ec601e468684be80f31d8c73980788b4b02dc012890713e20df22ccc909038306dc47f8025120e070446f459595ba3d6410984be801f04b4007427f82a609fa2c7c58f1211164e74a83fb0b23169c14f84a680930124445458f8d920604836437d86fa24222b1c283151201ae03583308abf011c44543dd84aa056423f800880b3084c1068059001210d474c83dc89f30e0c68744d5821a022a25bc62b0d9d0fbe012890706fb06dc5064321836e0094483832117f10a764fc835c836f0094483829d11160b9417082db114606dc4458025120e24042ef88cd10e21b240558a651fde05cc42b8353927640520dbc025120e0a7444582e510e20b4436481b68643222c0c0c0250302241a14ec02511fe241c46f832111460b7443880bd05390c8647f8025120e237c300829d96ea2402148c4d9153906de0128907098e132c80a81818bc6237a0bbc93b1419048e0358328816f23fc0128db1120d02ce3b8887081170cb4927821881130b145c7402d8ad23e7405e8f3a8057009c04484e9114a227c04888a3005a22ac38984cb115a3ba445786c90a0e022c3b180b3115219ac0158cf5198102ce2658ee9115e009c3d888ac8117009c40788ac8113132c27188a5113e009c4568b75114e022444085e3151a340449f8123115d022601388ad114a227c5ba80bd114d00b6265802d1102022427188a50ff6024483588a1113e228c01388ad17b61f2c5ba83ff0cea15c445390f3151d02262658867011222a4045889e81271b1c3ab86170642185c30a8a9703022a0c1fc80930991022e01388ad0bae02cc0bb808a8167009c4568f3916f902367568bc4811322940168881004e22b444f84e9011217a45ba88a6811315c433a8091216a17142e386770972104c0db8fbd001211644b88eb100aa3a6c40f402d805a229c33281cf0ad618c430b830d175e22a444f80910112228483587fb1dba2292044c027115a227c2f184cb0112022e7fb88ae811319943ad8353178213e43a8402d804e22b42ef86cb0996009c80a88ac804f02cc45480271162024445188a5005a13844508bab113d00b601388b120de009c4588091114622943b288af0a0e02dc2c88867113a058c44f84db01122bcc53e40278b1e227c45280b7016622a44538027203e0234440859110ce1ef426d808b114213842e5802d0a46480c7e6402d8b22219c44e8163016641e4016408b89b600dc2ea840907be022a05bc0b311520234440859110ce02dc458889f0bb60a44450840909aa30941f791db096d0a462f880b3052237ac05789ef05a20c042c8808d0f3a2292148c9ef09c2129414e855e816f227c4528091114602cc45485f10ebe2d6c14840b38eca0754457408d86fa22943b28595114222a444f84090b2200e443384d11faa1fec2c987bd115e009c283850f0a22009404888b10bee0c148a588a7011a02242b185d319be290424991490cc2061c2c184b50c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x322201ac01b039e000415587610ef2211c43782d90cca1d441b389b2803707a400d88f10002049c40d85cb119d006e00081270036012c60480350bb6013a025c1cf0556012c2e580fb10d5012e00083c0806b13840d686df0002049c16c8c09006a013c01b804b20de2352027c4e120de2322025c04b035a013c32b87750f320882027c1ad0dbe30d2025c001024e09c41bb8c26803706b40e78001024e1b7c15588f711ba1cdc07d886f05b2302426d8037080e00d42d7801a806b09c405a82b280371dd43cc81ad0441000600d8765007a00d41058001009e32bc42189bf030e303c02285cf1666453200dc0350eca00f4076804b04160004859801b11a604ec0489211000d04ee02588cf0416234c01a88cb08f20092079c175185103a6079816a809704ec1d680350416000400d86e30eca00f407680e911e2012c7fc805d0122154c46e80fb10de136c82240e981d2012e371804b1be20172074c001027615f40a0801b2166009c0a58143006a1d9401e80ed0416006c0488025091e238407d80e8829700d409d81410416006c7ea85d30812052c0488025175637da0a5c141027600042be90b30036009c0a1c00714f2341a0a0c20b0eca00f401a801b1faa009c217890f0282280c0034141806a082c47a801b01221d7c75387be827700d4105801b0dc6012c02e80910276246447a890f2156139c3df413b8dc6012c02e8091004a00d409d88f3121a2eac471413b8eca00f401a83ad0dc6012c02e875f02960244012820b003642ac26584e705721d9401e8035075a1d7c0a580910aa64112025c1e9075a012a06dc7bf11e9012e105801b006a000485980ed1e4100d61058001003604ec1f880070b96349c09d90ef041626a4877800107e2001c10581432212006c01385cb05f6234c16989230cb6197450b8765027600d401e86cd09c2011481f8c0f2166279c78b825b1e4209d429189b1015e0ad42c1858103a20edc025814101b50bee877800107e2001c10581432212172c00d903f2166009c32a81ad11aa41cc16982b51ae645420a1c5cb00020fc400390ef02860bec46a843111090bee3b2803d0416006c1f8903f000e47dc01341438eca00f42e5820b00360fc481f8007142e326a09dc22312ea0bec14584e100020c6c88084a30286014409d8a5282870c6c88081430647407402b431b89c2082c7c142fb89c2082c4ba808f219e16da105c743007a006c0ea41f590ca3dd444441d98ae2084c002860324d1036e1f9877c80cb1b141054001800236fc03281d902262622032c00100ca036c0ecc27d19ad062e25184a507ee148206dc28b0c1e05b2000c27d000102162508cbf08ca115c30a400180ca34a466b81d906ba1d940328d2919ae0bec0008827012d0006270803d0002019469480850316009436385710036132c66b81d903ea0bec05780db02ae1d5c1918007007a1c2400d8fd5004e2f4c3f941d980ca0bec19583331a521b1c2b88a67010a062c012820d0a0a04ec6218057007a1c2418d814303b10c8e032895c8637335c41342fb810a019469486c70ae2184c66b818b04260834086808f0226015c00481430636117417d431b80ca34a4363857119ae023c042820d021a015c0a1821302260024309818b094e116c17dc419090215243af87508573123c6b2418b842608343338e8f1e12002423b8e25100a0c9c66b408580ca34a4042818b0d8a4744145418b99ae0464198408580ca34a4042827d19ae023c19840858316021423284570c310216032818b1cb602120c5c4a70ece2532042c057249a019402b86c50ad6321c290894d094d01960c5801b00ca0c941918cd71b7e0464047810d02a20214644861905720bd62228e5508ae129a15cc77308ee264a0c5c065064636fc66b808f063a0d520a1c4e11669019613e8cd700ca0d14413835480cb09f466b801b1b7e2f5c5cf8827012e055403280850286083418d818a828738a430c813d9df23a52042c67b1c7901963098e291d2a115c22a84a680433a5421d8eda8037006c1d982ef00420a0c00d86c700ca27bc4f692731d0e3c2404283e90b720ae40a140858036199c6788f4307264482032c01b05061b1c01080650ade15a42b68a91139a4404042849907c9021600d82830d8e15bc2b68119094e144c8f98f0880cb0084419802100360a0c3638667152201941b391e102fe15ec1d78e0080cb006c3b2803d0122314c0768ec9000d008600d802112a23c22010c2f506ce0be400d85f713de1c0404880070506199c91989d5007204f47a686c7161a05fc62983810eca00f403284cb0ac2389408c831d0ada011488b8187004202148e68583099e160c2c485d30842243c57588d2810b443c1d24021807a3b2c0428020827b0b14427813d22dd0bd65f382f900360a0c36386670556291416491e302320fa467882fb109d0a068f18ed100a204b456f41d98e42007e00f8ecb05820764010401b8502006a16ac17b00d631da0fac4e71595006e00d81e98eca00f200dc01b05ea07a400d8b7105060aac63481f5081d089e1418cd71b7e034200dc2d5000e2dc401282ab07de089c20f84e11b2610d4294800700361b5c48c83bb1245006e01280070e1e141c39d8ff50776006c43c855909b6443a1ddc3bb004910d64868911121e2234218c5d5217d10b63568550883f) (q (ReplayFast.packedGroup 6 0x152c1cd802100b20cac74a84570b2502d6006805b1dae02542b586170042185402c89e8812b18c4000800d004a1c2448f893100b61814027cb7511d5008600680250e12016c76b8235115e34a44d68013042a15e422c80f9016e18c4000800d1dae016c1c380250e1224c446c86a9123e0084347860310510086000800d004a1c244988ed703622fb449d804e801b02445b5800d022e00841458119042a15e404a861d12f602dc305844109f243a41d4409581222dac05a800c804302445b5800d022e00844c4919e8043110c2bb809116d6003408b811100ae008427d8989045900860488b6b001a044427b8094801b00340488b6b05160084197820d03990086048802116d500360488b6b0886277c2808f09233e11fc2bb820d215208ec19683bf04aa003205ac117131102c63b8887c812b322488a405f92764012027cb1d124d00f61098393158900d638784f2804f0004498801b10fa23641718ba511f5007e335910a80371804801401598aa11842f0882b1f623a54778400786a2193a000c01f006a0004093876b0b9630bc00d8091000e009c1bc803d002a405a01ec01b0122001c0008127004e0de400f8bc30b9600d401e4015804e013c0d6801b0122007c00085cb000e049c1bc8301002a314c59f404f804e006c0488007003e0c0400a8bc30ed630bc2e58001024e21dc4488e3311e900f64398a1110dd009e3b2803d003e0c0400a876b185e210c05c80268037007c4df85cf0eca00f42e580ed060200544218095006a009400d800718a6013c35e848f0f9223d447980b111e1013e00f85cb060200540128b4509961d9401e80ed17861dac61788430002013c43b890f11ea0b043c48027017607ac0b98f851649013e00f85cb0602005400d8c53000e00944df85cf0eca00f4076809517861dac6178843006a0004093804f0f9223cc47888890fb23b2c5718103004e1b0c05d880b162209dc13c81eb0b56068c3b784030b15013e00d8007004a007c5a284cb194e025200dc025003e0c0400a809517861dac61789bf1086172c02f8027009e123c00d842710e9013e00f8bc30b9626fc3b58c2f00be009c1808015009d006e3b2803d003e2f0c2e589bf0ed630bc02f8301002a2d1426580ed22261d9401e86cd003e2f0c2e589bf0ed630bc02f80270602005401a8001024e1e7c00d40b194822c4401a8001024e06cc39f4095812a23742e5801e812b23843b2809516e202c401e801f012a0aac05a80b9a38a103a05ac01f1aba0252058cc69003d02561ef801f006a000409380270dc202c43bc80948163009c3708001024e0f7c01a80e510da02e45dd8025012202565e58006809f006c47a40358002049c37187170e220094048805c803f007c18383b1133e139c0558e7f007607cc0a080b105523ab46fd818a803f00d4877801e806b00d485980fb0002013c0038c531fb202540f4404f9be2007a025c0910049007e07d80b5009e050c048801f01b603ec027801f004e050c04880250096006a00fc0350eca00f40a18259008a03ec05a8091004a141c859804f003e0bbc05d80e702e61c9459241438eca00f407d804f01da00d48598001000e314c7ec404b804e02d40008127156207d47ba8404806b1d9407d80351be2012c12c8796806b05ac0a18c2f006905ae0a180fb13da0c140274143828603ec3af816b034e0f5402741a78002049c01e870b0ebe001c07d8c5301da050c01a816b18c6132c07d8001024e2a6467b873f11a6232c464836708122b944ff403581f6050c8e28007000228dc681803482d7001c00080fb05a20c14177804f146e00d20a5c2971615050e000830702860ec44cf84e701560abc3da8759007607cc154902d0fd5050e0008127000e1c4407d80b5051a39fc0128529188233da0a0c1d70062435a09dc6c50835039626880e481f703ec00a40d591821b1a05ac0b5119e03544468001024e04ec48782ef1036009a09dc0b501f71d9401e82ef03a902d64678001024e02d400380fb11e21b643b2803d01da2a6207dc0d50b5a013a05ac0b50ebe27b205acd7511e2243c05a8765007a03b407d875f0dfd03ee26591b6817709ec4b980bb1d39039e4db81db051d02d605a8091004a1d7c24789ed11e102d600a890f01aa223405a800711c2191c02788f124de10240138b09238a244206ad0ef01ce0354478800105f20c3a073c765007a03b40008127119e17dc47880d5121e1b7437e875f000e0db476440d58eca23c406a8091004a123c2f780b501be00f407681a7180e132c66c40d591e2000409380070db21d9401e80ed239103368658b20816b21cc1468f3510e5013e02785f109c242ac4f782ef0169013e3b2803d0076000409386e309c2039c02788d3121e224443b82df019a01743af8c031442009a066c0010816049a027c7650076039c4d48001009e27b43af8007019a42fc8e2912c819b013c4f6875f016b001c3b2803b01ce13840008127007a1c2c0138d03146e4302027c4e10002049c3b2803d0e1612ac16882ef004e09c400d8b3d000d00d60008127004e09c472e8d531b0e443200dc01b006a13840008127012200943b290ab180e00f42e585f7110a223406a850713f900d600d8df11111006e155801b006a012e0008a7d0ebe19940668bc103021d4427084bf049a091c4a68d9d1536) (ReplayFast.packedGroup 6 0x403580791276008483e8091004a16f40498d3d0a4a2c5c47a409380d601e449d86650ec6008404880250a0e40142e78f1104d63562035c0790ec619943c98bd91ea6152a02dc8d10bba232202cc021007f23444678b751191008e0008f3b115a3a2446b40218042008c10986650c6215ac30a803f0736002421f816c807f008401186650c6202dc2b5861500b22e8474a8457064100862b586650c6218540488023017628a42d38e55012617cc2e7805b00d6008401f893b12aa3fea05dc56b0cca18c430a80910046024c6c2805b007e173c010893b1c7242e47da40938c6215ac2d184251b8d016e2b586650c6218540118d85025215ac33286310c2a3614035803f004617cc01d805b191a1d8c24890b919a237a47ff86a11452085c1e385a701ba03f424e80f480b717cc2e786650ad618c430a803f00b6361401080231f821d6c1a986c9237e299471c8a2880d700fc2b586650c621854011809108ee0ee472a89fa807f15ac33286310c2a02440fc875b007e01ac0388e5509c60212035c6650c62008c2b5861500d6024425f8757012639545ee40938cca1d5c31880230ad61854035807908ea2e0482a406b92e202dc1098009097e01aa01fc6650ad6008c01f87571322199401f8757236618c42b58023145235f4049403f8c6219942b581f90eb6008430a84bf0492000465b8d850d3e173c2f98ffa804300042b586650c620244489802110f600fc03c81f911ae1d6c0b189311a5e32dc5798665007e18c42b581f90c2a02ec06b869f0bca024a06bc56b00f2008c1218229036e09b205dc09108a611b434a80ba807f15ac33286310c2a36142b586650c621854215803f017102ee0e98444804315ac33286310c2a008400088e91226024401288f90ffa123c02d8edd124900fe01186310cca1d6c01f8fc081730004048802511f2123c3fe800d0561016e67a85e508390086000856b0cca18c401182030122008403c81f9115a235c3ad800d126234bc02d84bf0426230c0b2836906720c5202dc56b0cca18c430a875700b646cc0e0839b016e0024035c43f08ea4244264405b800219943ab89a100f20244189905500b641f45ee86311025016e000866500f2268449888d70672013e0068720804718c44be40219ace2f443a58286801f00841cb82830122003c0368023059e06fc12581c506520cc4589812d0239008e007807100420e5c14180910ac6092c10789c50046306c027800105a241f41758ad6809f0004010809120fa009449891d318e6244a011c00f012201c41cb8563049e035a007c28301220e5c007802307ea02e2011d1e30176048a007c05b05060e5c16780910046013c0bd800f0662054c7ac86851ca1013e0118283072e0b246418329053604f2011c283072e0b3c363817f039216ec2b985bf1bfa3d647868471168648dc34f4021809e0a0c1cb82cf004231dc56e824b1906086402a805104520a0c1cb82cf00d6255c0cd856d102a00243388f5908e21a7a010c283072e013c167802102f6092c18f91e280430a0c1cb8331025a013c16780911492016c011802100d612fc0098c3d001e01bc3ee402180020e4403c8021009e04b45248283072e0b24167809100e201b40df8253048a071408e8f59011e112c291829901b6173c34a9089082e131426582ed1d2a119c28284971fee305c48940db8d3e412c2d4402385060e5c167802300d6094c06bc3b91eb1008e141839706620b3c048856f02e6003c0a980230b4501ae0e4866b19ea17947ac847b130a3c3202dc283072e0bac164404f872e0a0c048804f00d60ca2027c04f072e0a0c04880bb049e016a05dd1e304320144768404f872e0a0c04880b9041e013a05ccfcf001d013e0278f590172034c74840b9800200840278f590cd602547f6828301220e5c16a89c505a202bc50680010122009447c87fd17a502560009018809f0a0c048839705aa27140ab84bf05da035a010c001072e0a0c04880251262031c010804f1eb20254007820f02f612fc7b682ce812b0e5c14180b9059e0e5405c804f1eb224b404a800112620a0c52f8897072e0b3c0e289270bb2068c06383b901760ffc69140bb80020a0c1cb82c905a2296c498409585060e5c05c804f1eb20084004847b08e202ec194812d19ea292404a40bb809e3d64010800908e20a0c1cb80b919061f3c04a40b9872e0a0c0488281009e016e7ac8bcf0ada03441dc404f80420e5c141804f00b602e471b91e2817302447688051025a311456e405b872e0a0c6f782ce809f00841cb82830122013c007c329001e0cc2027c021049e3a42010c397012201bc036802102ae053c2b18f591302081407981830d0a1a1c2d14021872e0a0c16780211eb226140a98ebe804300041418397059e068c49880c7125a194c0108dfd036a30f444b89270bb230d2010c66b00de0a0c009827f13020e5c16482cf00da0724342876300460bdc0f080270b520f847b1400d801a33e40489000801b003476b86650002003401287091262016c3028021009e247a05ac61700b2185204ac2c9059e07244ab81e70d3d008600680950ad6185402d81dd0041027604e80968043000400680250e1202d446c89311dae016c0108f59115e02542b586a90b42173c6ec4021801a016c13e800d1dae016c04a856b0c2e084c25f861508ee))) (q (ReplayFast.packedGroup 6 0x10210bc05523e508561c48ac884273ab411740f7851203da0fec57703f908462b48a76841f15cc369420b85062a22102c2e91b75080e2b4899483f30bf46d541f58b9e13d20ebc2f703ad07ce6fc80b083e31aa421641ef8cd62eba019c03300b907b62b48e7083d3420405841e1a2ea07020eecf3701b5076e73c80b083af032c0eb41d989fe00920ebc1bd1e9a0b3436280a508221b4c1ee84c8839b140c01241c58d8a15d40e28573039907562b6856f01a1074634f869b04c602ea0e6c0d1059d0276848809c837f0ba416340018002369a0dbc0010ff906a600081a88363000487f4165800205920d3c0011b89062e0008680830700048e9417f800246320bdc00112fd05ce000915e82db00043f4416b800240ca0acc00120e1053e000907c828700048204141800240d209ec001209d04d600090248253000478d412780023f4a091c0011fd90486000883e820700046d140fd800232da07dc001196103e6000831081db000444a40e78002244a072c0010fbd037600088d681b7000449540d7800222b205dc0010ed902c60008930814300044744093800213a2048c00111f1023e000887a80bf000449240598002247201ec57115c1008604880250042024c02f803d00b202543528001017502160b0855880cb019c050405980022494493893b000224944728b1f1fed00f6000809300b20eb4010907d011e021401e8065004632dc37540a1a01a0d72042c0010042024c02c805f010a023c050907d0122035c058406580ca00847d98c5508c22cea06bc0d7121e2dd447240d78ba23764067c8a516ea227a058c00120fa247c45e8cc313f900f604286651eb200f425f408f8002024404989311a5e008402c907d011e4622050ccdf01220bac13d8cd701a2209c04b82c905460544067408f800223a4000809312620164048800d004241f404289131a5e19940328721066609f466b88270bc20a9c0f882a310f607bc34f848303d90216032866501220214038806d0422028410986170c321b142bb8e3b011e0bd2050c0010162017c02c80930042035c14380a110e6244c48a82e316fd028600080b10042024c02c805f01ae0284143907d1d8e000483e8f110ee2166c5fc887c81430084049805900be035c0008505010a019402f802104f6335c41384a70bf2028206bc00120fa0eb4066893f15ad033600091af118502c6000808500e20194332805f004202441cc9021048e332c2bb844508a617e434f40858002017c0498059075a008483e8665097e1d5c04280b11b52150484a80cd0b9e0e7c0009104819b199404280b100ca01641d68091019a3a6c02a84531d6d0336332805f00ca2b8430a40b18002017c0328059075a0084332847508de17e430c869f045208e2042c0010cca12fc3ab806500b20eb401080b1010a02dc7ac8da90992033436285772202424487f40cd80ca01641d686650c2a493406640858cca12fc3ab8059075a021460983a0810b19943ab805f012601640108085099103362368238810b00041b3907d019602142cd8ad68163000402f80210bf10216000889510f60b7c06e405f80ca19940488085016e001402f8971097e288c06b8f591cca1f5202fc065024210ac04980b90cca019409085710162173c049802100bd02c620e85c4810b00040328121085619942b88617012600840488085157e092c0bd80551d362fdc2e785ed038e013480c90050171013625f804d0ead021600080650242024c02c802120fa02443ea8c5d1bbe0f9c23a85cf082a021449888c31a5e27f2042c001200a315465b406580b20eb4048863700ca0214066868f0c06317455f809a810b024401280210126016430f8065010a000483e80db127602c206dc00120fa036a042c00100ca322430f809300b2008483e8091004a0214072806b1261039607284cb01ce032c2628d67015215147cb8a51026a12a2073c00120fa0244012806b000241f441640e5800241f40488025016301ac2de40858002019430f809300b2008483e8091004a039404280b112610396000907d00d6245206ec001122624c44618db510f5021600080650c3e024c02c802120fa0244012806b996a31cc45d4065991201640108665012203740728971072201ac347806501ae03b40738da90012021469482130d8a15dc086833081cf000426585450982130c65b8a83081a26b48484085899619944b88093012236a40048757042603e430e83e30109035e2b880d680cb000407283910d1e1994644806b12e203740498059004241f4048891f115e01945d980d7124d0196644863500c9039631a8c8901ca01962bc8e9500c9039606e893b0126016401080e501ce16f4076ca15114e2c7445440e78cca0a0c11a8bc481cb037431a809300b219940488025140203942e283ff01ce36a4786875702a6148c0768e95145d03b649d80c718fa2bf2073c665012228040728603135a49841458bc481cb19942f6868f0fce1d3c70b875102b211dc4d68d6881bb000430f8093004241f404880db804a244c639893081af076454a800880d73d642ca8533097d0166000809300b2235c03589250122009403c80bb91f2123c3fe89131dba23a2049c6330eb614dc3328a6d0e6234fc1c78e12802b00547d940598002008483e805900f224ec0358093121e2c5c486409380b2) (q (ReplayFast.packedGroup 6 0x5740e5808501ce036c072861f000e02c405d86290a2216ac13b805f033f35fc37785e5033d09de02e80dd02c62bfc22f83730eea14c42ae8485014109d630f844d089e114431380b11e3e1cd44ee827e839700d402c85f30c3e072c139c19d04e5072e3008164810b021401a8059039606740b2861f0be609ce53885850b51072e01a808501ae05940ae80490046023c137805901da03e40e581ef00be06b4363840101421c1c01b85db185902160ae80dd006a016413980b1000e0212139c04b0d5e039c38c85070173003c4fe81c0810b059434480b3179d01260ae80dd006a016407380db01ca09cc13a804b0c7e06dc16080b1001e18a428381c1017209e413b8049012a021213ac273006a0164137827509c6032c169cfc90d8d09d6139803500b209d4160c565069909d6139803500b2057435780db0c3e02c405d80bd04ca2994109833317163aec282859d02d909ce0ae80dd04de1aec01a805901b6187c06b816504e609d405e80ab000e02c431482c100ba02ec16a8c5505a50b561fd8ce10b3a067e0cf807285a7039c161ca7901210b0605880e701ca012c15881b7012a475402480b8856302ac36385851c85072e0e58bd684132a640e0404380861e94317415d82ba1b04137803500b2187c104816505e6349426382130c7e132c6c08091036e02842f28b5900bd08267f5815d8c3e00d402c82c302ca035c0ae8209011e039c16082d484130a241408057033e365c1048ce103a71724033415d806a0164161816501ae317c07680db0c3e0b4c025805d02ba012c02e8523051a0a3c158811103a636042b7811882bb036c01a826f00b21f3c0ae42d38586035c04780e705a601e416acf7501210b4e01a80590586035c07e80e7011e1b0402e85290f120b0404842b18b9e179415842c184de039c03c87cf00ba000416042c3806a016430f82c3059b0ba43008ac30fde0aec5e782e90802024c3bf42c384de087215dcbf3057508761748d250d160fec10e42c18d6e1aec5de42b990420462158cd5f00bd098e03680f300810956386833d0f0e1cf211ccc1d1efe17b40de8ded01a612cc92c820f01a108d612d8255001105fe3b487310e5e098c4ec40358afa060c4f88034828b054c08f40358afa060c06d823500ba187c06e8035028a07041b6817f038b2bfc02f417f80ba03740e0836d04fe1cd406d870d0afa039c080813702c204f4250817f051a316c0b8813189921044098417f80ba148c23b817f0cde152c00484b903362304214417f80ba03740e0836d01ce096c0b8ca1101210586147902b004904f66068c0b22720a32080c05d01ba07041b6827f0e6a0ccc06d84a71bbe0094080813d035207041b683ce828b09fc525408381b645dc02f403581ba08d402e80e70a5200d404183730d61041614183510289020e01a80830382039c11a805d0a52036c386810508d21cec0a0814302b22ffc0bf85730aea07146fe8008820b00d4073823500ba14a406d810502bb2d9402f410581060704073823500ba14a406e80db0c4a188c0728239020a0584158836706ea05cc39487a302ba039c26582b902e203f215cc091099a12242ad4171850605c2158c0e71cae0172082c52901ba039408242398a5203740728509020b1b3c3be83750d6100d6073823500ba14a406d870d0c4a188c2fe810504721ad401a42398bfa0174073852901ba1c3407283750f0e16ac28484f082e32524065894517fd041606d85fd046a017432e80010cb6020c0e080e70a52037438686250c460394080810506ce0dd40b987870ef616ac28484ed05060394247849517fe02440b881c523c50416073805d0a521cfc080814102b20a0c5ff85730aea034446080968107039c11a805d0a52037406d870d0c4603941b6800b0d621adc32d865d0bfe0c5418c8083020a1df211ac57d1dd2060a0edc04503b63ba448f41db92762e4c2e88b28809b19f467a847b08de3ddc11c40278c3e009c026838d0a820e74158875b046a29ac136404d933a009e010802713ea150433e8a2d145611ec67a8183008a053c00f88fb11d6076c51e402780420ae43a48027009a2fcc0c18045029e28c447d88eb03b6000c37b423983da17948f68238809b0e742a08413009a1732013c7490e9615041c68569057a0cd4022887d11b2060c47d802703b63c0a15ec5750ae609ec17680c31e9a04ea15cc021183a2f3c2b48183008a053c0ed83d6856b031c3bb42b3927a035c16980ec827715a409d425190ae094414340b785d62c52016c5e90059015602a843c816b02dc05a42b18eb613ba044c2bd0111084e2b68212855f13ac29042a989d6153a008c4eb00210476275811c853713ac224411f89d6047a14cc4eb0a9100962808024851f13ec012428d89fa009208ac1150049046608c8024821f043c01242898a260092140c5170049042e0858024822304440124117822e009213fc515004909c621b802484c71464012425b8a7e009212cc4410049095629d802484a710cc012424f88860092125c43b0049013e38c804e820f1b14083411b8e1e046a124c01306b509160388aa4836714bc0d9423b8e2a3f6211ac75b0a8d00b623e802c845f0e342ab422d963602c2114c16b1645066e0b58c58831317cc0cd408985860222052c0a50311088636489ce843302947c040419a62) (ReplayFast.packedGroup 6 0x310c6eb84a3094e023c1fb82df01da0c5c5b180d117c2047c04b41c980ba037406784ab0db2015429a8aed01f6041410440558956037416880550156023c16f80ed015609fc049816d1bbe05840128c7910b6292a02ac27f0956033c13d82d10546015425383511c26377c2318025051e054c73783b91eaa0402067c1c9019e0866774805c83ab0d841af40cf8db600fc36d80ce8393008c0e28fb105a2072436d81d505a2008c0e481c51f62037407381ed812218f40e041d58e7228dc0e580cf116607463888a42839706dc26f82d70ff507261a88e84806302ac331821f0ae2266401891a8819f0b5c06788a6807f00fc06e41c5856624fc06e419f84b20a3a0cacead1e5e019a0c4c6c50af215dc4cd407f854601fc7564179804a0a3c0a98bf4816b02d44ae417587ee09ac2f6869f216a11740b6415d82220574685811882cf329430a415d849e15dc30a41478aea2fa2097c413025d0506362857702320cba097c4710da903160628a5d098504965458090822715a454a410d84960a3a084c0c902ce1a5c0a3825b02b5033612080e68183000459740a982320a3204ec2ed23cd022e2b9841107d901f615685a680e3036c0e2805c809317cc139402f9822024200bc7630d8a15b42b78079045e37740e4802e800f001c02e80710092005c003807900b9012602580e7006a017a00bc07100be001c02e804b01ce005c01ac0911756028200bc00700ba012c073803500b23ba4058850701b601c4389861f00fa1ab400b809900920704007839112ea088c13e8bd70116019c2c280a9094e129474a845d08ae13b429187571b520c743ed8480813331541fc809c809312ac073850701ba023c02480cd01320aac30080ed01422d3c01b852b0a4e04241b580c08213058c2e140cd81ba023c05ccc0901ad027675684e318aa3abc23082af211a04bc0cb809c80fb012c02c80dd01b61c4c03e80b909c6042406685f302fe067c84891250bcd0426271897504460a2c84882d28173035c0738ee9016203740478c090382088c06b804b01ba023c60481c112ea141c145806715ce02a615182a7033a03e2045c6730ce21d2440a800880fb012c0738ee90162141c05c80dc805f00bc1674071806a0164003805d004f187c013804d83da15a42f28d7f03de19ac0cb8faf038e01349288256808738c45bc80d30409006657f80da800f010c01a805901b6187c003807d016218a43138019038201c402f80010152022c2e785f301da357c5e780d681531c34054895901ad02a63628213059a0872045c17f00be039c2d083fb011603b47568d811a4a0b442a682e901ad022e02f870d01ca062409286cf15fe1cb41bd40718382039c2b486ef0bca05fc038826b0312067c051808b0122311c545894701ad022e2f2819f0ad22a5457b8d6300121a7c10c8653010b252c06b40719afe065c2f2817f096217942b4817f1be638c200cc07d000e00d402c87390086187c00c85690dde17946bf834702fe01c454a84f91ac60214084808b01520d0a084cd7f0bca06540ba925900ae0424196408b9c62022c054c06d022603cc196408b8cde074451140858bca15a40428189033e1352038c5e502fe0a2c37783470ad21ce40a080a901ae01c4042826b0312067c623810d0146022c04b8367070a02bc87181a3056d01c637785e502fe02a41a38d7f00e20e141c1866f172e438c7ae8c4707921a6a038c5e502fe0a2c2b485a11afe01c482c8c7f205d01c6038866d172e171a054c3471afe17942b4838108460924079832d02260434337926d00ae33d423781788033001c01a805901ce036c02f8001003202a402f81cb01da057405041cb80be1ce40a1861f0be605fc145819f02321c3439d8aff0a460d9c146832b05120d1a0cfc56f185505762ed85671632388c0ae40198032017a0bfc56d16e505760d180d707022ffc14181d5059d01f601a8059000e01f4003861f02fe039c73480da815345dc048407d80fa017a042c5690bd2325200cce6901cd001e00c80b1006a016406d861f000e1a240e0808506de017a042d14101b9006606e803500b21ce407380db01ca187c38c80bb010a141428880a901be058c07e815d0132017c57f81730c0203b400c80a08153037406d805901ce02a40e5805e8153023c39c8719017615a437785e51afe16848ca83f9046201cc02b81df0152375c6a84085806a0164021861f010a067c04741cb95fe2d941b88102833f028439c87190176037406d80bd02ba03b402f80010bb6159c24980910c7e035c0b982b3184d021606d803500b2187c02480990109006631486270e0a1e1401b80188133037c06e802305be180407640858e721c6405d815d00be0374073816315fe05cc0428601013203b455b80a082bb07b40cf408581ba039c0b185590e7205cc06e836d03820a0c07381b70a522e245e7856d03aa0ae404b404981be03f2021c03501b60574024808f010a017402180fd01ba039c0b186af00b203940e5836d06e607040038275016218a40b1878b0ab1072e06e80e702c61adc35786bb00b203940e581c1000e09d405886290e420d0412a85aa83970164189816515fe2fcc02f40438092023c0ae80dd039603b4042805d006a039c072845104ee07041b682df02c608946da83b5066e010a13bc03500b2012407e8451011e)))) (q (q (ReplayFast.packedGroup 6 0x3ab43318411020d0046621864103ca1a2428e8093094a019475a8ddf002242a489b90a2810f00fc0598c430c8207940338577179e02cc01f80871886126c07e8689014a014c0944087988619040f2806701fa1a240528053002209ec4c7811c802309fc14c8c430a3e011c0b7868901de03641d1801102b5011e2bb89891a123b9c21f8207001100fe77480b30d12310c0528053010e02ac13281d507a2011c01f906d0e4e1b2c4714047919e2434023888c810f02cc6218689014a014c07e80871d8203d2043c0b30d121474043808b09320ff41f08f928117021c05980fd0d121474621827f014a014c09c813f1d5a022c08e413f854e064c09f408b81160a6c037847717e104e602980a501661a2407e80871886126c094c11d007223047c984111d5a019c0c981290bda0632043c0b30d121474621827f0a0a02940298139093e0ff40098171146e1c540cc816b027e09bc0438b511b06227209fc13f054d0666098891682e309f4670813f833206c209cc053014a02cc34481210126129409c813e82d7149429488fc827f03f44b0413984fa035207ac3d10de1034e55187e111e102ce07a86db0e6a1ccc51d80ad01a61a143478095014a014c059811c826304c448688e10d9617747d34131946e2a8a090c0fd023903d60528fb30db603f402987330e6a03d4324868f0d0a0ff485a811d8dd61bc436581af123103d625d84a6814b014c06e80f5043e029419983510e5600840e0805d06da1c44073817101ce01747d98ddb011d029605280f501ba09940478ee90c66039c07e805d0e6a058c28290ad04fd03d605280f50a0a09fc621836104ca039c06e808f02c63ba402e852901ce041607e85588203384c32683fb0786164207ac0a501ea02ac08282650582375c709809103820374774864900ba3c6408040f5811e039c06e80531dd2017407a86db014a09ec39a864b147602b415382a305d606840098f6081eb0ccc1a88ddb0381038e1258160819f335c41382a6814b029406b80dd1dd218cc073805d01c6033c05580e71496375c0f640e39dd2017405280e70c66035c06e8053011e033c07140ef8c66079410f872b188609f411e8129027206c2071ca4b0e6a3ca40e040a58432035c06e80e7014a033e722827e814b039c06d870d01ae037405282c2816702ac2538e5907c2333a052c0a501ba1b6c7d980e701ae0dc40b580db079e391457f81a9051a017c4318ddf0262129a052c0db01ae03741b8816b0a460f3a029cee900a5021e439887f0a52290a02ac86d05c62322029c0a5010e03d40718039019e0b4402a84e50a3a014c13d80ef0d8e02cc08e86491e5a048418b84a707ee03445b18097213e047a099c9891e15048613d829f03ee088c03383eb08ce1a5434c87ec81eb015405284e5010e014c0678a3b1719038e16880cf00aa029413d80870a3a034c07a83670592014c0578c5b01c605841298e2d051903d607a82e309be22cc46d8b83148503d6439886910fe21bc29681d081c703ec07182e310d221bc78c887e81c7031c26f8bd31195038604981eb0539034e04984a2814b021c28e80cf04f60b4453280ab04ca034c0c784a707ee030c04b813301ea078c05240d3810e147402a8fb3019e15940828ee9017e00fc170888d1112220c296836d03a102fe46d82e11131021e02a80cf04f60b44709826505460a8405680570332139202ac0cf01ba07f413d82d1039202bc0698a6504ca08dc02a80610595015606980ab019e099453282371886375c04883631c26041406f80dd03fa0724057827b0556073c0c782e7094e1e6c1fb8783010e025c05f813f023e012c02a40d381ba033c13d82d1011e0b7c076812101a6384c02b80ad0545034e16880cf01ba023c16f80ed0242310c13d80e10546128c1a881c101a6012c104809281c3033c06e808f05be03b40908c4301c21cd40298a3a81c3033c06e808f05be03b40908c4303fa0724057827b05a22fac070849d153e0a72070c0cf01ba023c16f80ed0242310c168835103fa072405780e101c609ec11282cb037206d403383e907d60584233848301ce398402e8f6302d908965e780ce81a7037416f80ed019e07f402c805d06da089404880d30239089602e80cf01ba07f43f0805483fb0b0404782df01da41d40ce917f080202b46888e1283933ba40e441eb836a07aa0e4c05901ba033c13d82d10392024406986c7023a03b41018a9105be032c047411d84fe033c13d82d11f6200e407783511c26047425383171bbe0fdc068828f059606e411a411d84f60a7c0b081f704e2019a077c0cf04f60b4407782a281a7033c05080dd04f60b4410480ad0156023c01c82df01da048462180d306a22e3466682a11f8606547028263023904861b08ec081a7037402e80cf041202ac04782df01da02b413d82d101a63f0c0ca80db01ce14a41128121058e37b4259820f028608ea090c1a303fa0482112c27b1efe0b2c02f81a303fb174c58c40d381ba033c10480ab011e0b7c076805d04f60b44709829f044607dc03380d31efe0b2c02f81a30ba62c6466b80da81a703b402e827b01a608941638f310346048400485d3163207f406d4225858a425c1d341f7836a07dc522422384f612741fb829d16c606d40fbc2cb03ee055412383a6841309ec1689011054608dc1a88e1306c6) (q (ReplayFast.packedGroup 6 0x15c42f68a9518ba051c85a80bb233a3ab403381e703be0a92051cc890cc615c42f68af7152a051c85a8e670012028c1de422180c6088403481288443018c6278128841f0a1c42b81c3106e027c84f41678cc615c403481668137198c2b8858d19be023410790b5049e17b4186809a84370ccc0ad4219808a01ae0358c00842719ac24842078a0a08aa03bce930d9231cc110861f066605fc03b41e984f6084c363411f8f5a28e405582bf1fdd018e031811f037f054c0d28f8f0331047e03181a9023e06bc0cc85d716f9047e05e81bf00c7018c08bc0fd1419018e0318177022e004402540c385da09ec53282650156065c1148e9d094e0fe40614063822e008408f80450096243c2838062828b01e449d411f822e0084022804b17f2174408f411783d205140d481170332086c10c8117028a07a40d4819f0332081c10dc60102a6176413c420794c2081c10d41f58ca6086a0f4c6c9028a045c0f48929118e236c48b81f5116230243a2887f017a22620fac8db0d92180411d41e9828a090c0f48a370ffe051412185d703ea443c64e42438d9222fc13788d283d3045c30082430ffd051613b811701e2054c0cf81450352091c13b81a9022e03c40a985d904e607a437842799412069213bc277022e03c444c9111125109de3ff811701e209d612188e50bc62242139c0f104f60ba4692868b14920fec3f782ba843b09ec1748d250d160a2410e424b85fe138c26341618512092c0b08587054906fe0a781be84df0ce4487855513f909b60558fb305020a240fc41bf8352387c0b7412d83460d9c0df410d851208d4086410182022992068c27b1b82335c0338fee816f0bac13d8cd70d8e3704413818901a202dc04b812d0319098646988d1119e2b444354259836e3b2200ec409096a162c0e280af03460d9c00e4257927604520dac1930352201c0cc4191836a064212ac567001907ae0f587e10325092645b88b4848f20ec0dc41bb83764852121c5d90bae221a098c663026108ee4f18898846f0a0402b423185020a2402b41b3a49a0df209cc38117090306010822a800b198c2b880050c2a04e46c280c0813306cc0e2402fa2ee036a006c00d005d00460088098845f0044157422d801a290a0f9c01103e5003e008800e8037004400d422b801a3302031c00d00c5000e0088002845300447784225801a14e2111c0110459087e00887e2831700440c5421b801a08a20f4c01103d108660088a6e830700440c1420b80223472104c0111fc5081e0089052829f00440a741fd802243920fbc01121a507b6008900483d7004486241e5802240b20f1c01115b10756006846a833700340cd41d1801a0dfa0e7c00d14210726006873a838b003439f40bb802202ea0dcc011115d02c600880b08363004446c41af802221f20d4c011124d06960088914833f004449a4199802223aa0c9c01111f50636008836482e30044328416f8022247a0b5c00d0e450576006871c82b7003438f41538022225a0a2c011118904fe31684b6822f2cac08b4025851218d4012413d8cd61d8c59b41398a361a6a09ad15b119104ce30f80450ae2198c30b86151b0a2f341a441318c2e32e434e824304d904a61e88bf88243093c30e411f8022247c0a78854823b0f44836411780221f42023c1111912011a054c28f049e02a2006c011001904565959014820f0bc40eb838a81ff0bfc0b480a701fd00464f8801082030944156885681eb03f480a40ef846a067c14681170011038e1e886ec81b309ec17583aa8193198c5d740c18bda0d22059c2d71161029616b8fac81170714836408782860302037c09518f9002e00580e680db24342ee88e080a7391406b402584960094023c15d022e262201ec4a71bbe0092019c137025a0104253403199a60242008cee90022384c28e80a500663ecc0808053012a00c413d811d057a1b1a018c0111c26147401980a51f6602540808053007a0474378803107a100f60088351146e384c28e8033014a3ecc04a8101007a034c01fc921026a14f4476403d8022384c28e8033014a3ecc04a80ab02020d8c1a88053007a129c3248ddf00820fdc22d8179051e054c81c8e6f023a1bc42e783d10d3e438c0ef87ae806700cc0088e130a3a0404052805301fa00fc13d86c7023a1bc484d857307a203447bd403f81fa00cc0088e130a3a0404052805301260a7408e86f10386173c71f403d8a3a00f407184a280673ba401f801106a2384c28e8101014a011c09888ed11b6248443f803314ad011e07e803f0022384c28e810106c60294029824b051e00940a989891a1215c408e403f80220d44709851d02020294029803f1ed604c4023403f80a6029400883511c261474080803f07460d8c1b081212136086c03684a71bbe01041fb8179051e04540d882350cde09844b7406d852a035201fc0fd007d011e47685dd124100f601e84a2807f00fc3754041804a3034146403f8d9604d443a81a511e500f60b0813d0941004677480b3188600fc344851d0a3e02940298011015607541e8803b1e4a315427183fd008e032470e4011807e02cc621864103ca147c13f8087002201b413d82a7178a335c11580d1012e01040a2811f099201bc01e404184f6010410585b1026501b6059803f010e004428f80fd0d12310c0528053027e3ab4023806d023a) (ReplayFast.packedGroup 6 0x4c02a85dd1fed004e07e800380c600ac009893f00062fcc0614013817a000e031801f00260084001802b026a053c035804a803f018c015801f032e053c009804b0042086200fc013004200ac13d8a6504ca00540c381e5045224ec0b683fd07c2007c5958c0f03b63fdc5e3816e80570114009802d00c600ac69082d10ec60f6c00bc7ad071a09ec692868b14921bbc1fd801700f90116031802d0056025c00981790096141c36480c0805700b4009804b00c60114015810f1472319c057805a80571b24022802d0026012c03182d1098e092c0f481e100560b6c444848f0042055c4498d571121016e0d282b5032501160168013023e0f44031805b008a05fa016c06300ce00b407840678026042c0098b2b028a07b202dc88705b6227a022c4d903d9006e052805a8027018c009801b016500fe2f690b5028e3ab404f803f03ca413201fc5ed007e1a8c34d8267014605c201fc12f0919006e01f801300c63484087801b00ce05fc49d806305a201142f2807700fd0116364817c807f006c03182d119ce09ac2f680670026031c022803f19f6048401c809315660804032c21100ca01a4329824101020a2414e40819866015c14b8281094501a62f6806904d61a7c0ba8d4b199d00fe009806700360844022826b0bda01a40b380810d3e194c01f866e808b067c0fb813c807f24ec01f8045029e03141fb820702d90316756821b1ff900fe0638f4917620d9c64d803e810302ac04081f9091a05a47cc83d28103117422d816c80cf019c00d80810bca056a040c01300ce006c031810f05a2348409d80ab09c63ecc62a8eeb010214146ef866f1a120312087c15305b606e2062c14f0455019e0318013018a006c1688ce704d617b401c8fc703760804004c00900ce0a4c569815502921e3a004c5ed00ce1b147568293152a104400484c9182605343c7406780d209ac2f68c3300ce16fc3634067821e42d434f806708ba412c253410f8cda122c34f40c5818a006a065c1a502de2dd40cc40c584220314136401380362fcc0658063021e0b4400d819b09ca09ec055826514ca25cc0f2822900260ff40b6419b84f617b40de8c1d1efe37b45c7815521da0af472640cb821e09ec00d806305a208e42728d6104a237b461f80cb13e6083a0bec3d12029043e00d806305a201ec087409782a60b940d7407b80d201ea00dc063012e006c059c0b302fa018c05981cb0335065e0d882d7037105f60318023127e00542718c551d5a0f842608523033502ce05988da822b21d417188d08037025c031801b022a04d60d882e102a5045604b801b00c61394061817d00c60404272401b8036025c300825704f6018c06380b7002a09840ee82e310ee21fc8618868812f025c0d48063022a06bc172815301e205bc2e882dd0372006c0f99014822b025c0d48063033204540dc82db02a603c40a782910349045604b81150332069426c8101041206d435681fc822b06640d281a900360a4204bc115012e24ec09a417d927605f208ac0f1012e0452070c27b18660a240704115927604520bfc88d05b62292084c03b0496138c7578c551dd6042428282891bbe3ad402b822b1312207a090c8a505ba21ca08ac6c90229038e756824f0d8a09ac68281210c2a207c7ab824d0c6a2e4434781fe812f025c07181358d9204d20bec6c91e2240520bcc88d05ca21ca09ac2752029038e04b86c901e2045206cc4e318663abc2308c548193485c102409780c6025c84784cb00c60b4407e826d1d5e02ac62a808108c23d24185822f07c23c1c260878f1f320aa204bc0fd0196406c6b3847b154d018e07180c9012e018c09a80c703de068c06c81e302af07bc10880ff1df6065c0be8a490c8a135a06cc1930332134c06c81568193018c04b80c90269055e5468152819319ac2f290b503f5025e071819f00c604d4064809702ae038c03181eb0dde179408987cf1dfa0a6c5608eac82af066410881530076178c0ab415ba1ba1f3a0abc5e506121bbc02b80fb0de1025e09a80630192179418485690dde015c0568281094e0fe4019c097006604aa09ac0e3029e04d40b7413d841208b209acbef0331041e2d587810f0e2ff203dc5ed04d6041c03d411d85d2043e1018bce80e702ec73a807281c7043c08e86c900d6018c07185e50c3e05fc0fd410f80c6038c2f283090dde015c056828104be128a04bcead021e025c22381d924a62a4c0ab926c82533de444c411d80c6038c37785e50612015c108803b01f6283207fc2110bca15a43b181ef042603fa021c2110bca15a477e804281ff09140e340fb899603fc07e407f8dde3d242f2830900ae02b409582110ad20a04253807f09460fe417f8ead021e024c04b8a95097a010a064c5e506121f1455f80c881c704a403180e30bbe17b43358a0d0996019485a9261199e03ec82c8940821701a409e40e381c6047402286c917f204d465a805a81c704a40bb806301c6045c062c5ed05fa31547d984e30156118406280811d6a494c15440e38d92077c49d80e305fa077c08e80450d92018c115815b0a0a0ccc08b8c0501563ff41ac84a71d5a377c02083e102f20a3c68c810b1cdd01ee03d8bb683bf0474364822b0a0a3ecc08b4135916a177445e411d823a088436486eb099604d407d824916be3aba08ec06304421b2408e80210cc6))) (q (q (ReplayFast.packedGroup 6 0x7400c8653000202ec0c0401d8006017400e80010032070410e8084803b0064318856b19be02341fc824f0a863b4a00dc003003203c407682d900be06b402e81430695006600180370036006402f81430006024402e8c370006053c02c805d01ba004c8be865f0cc200940ae804f06820072012c01300aa143428586cf0006024429a811a803b000c0098055012204fc112877c8037004c001801d0032037402f805900ba006c0768067101606ac02680e68037000c02e8019003a00dc048802d011e037402c80e70d72035c1758c79005e006c0128237005500be001809100be1414017802b804a3a54015402d800602ac073802d008e020a01bc0030026006406e80e70082141c02e8529006e023c0b181048083004c001801901ba0104076805900ba017c0d5880b01ce0074031804d8006017c02e80db08be000c009805d01b6017c0a7822b00260154288850f0d9e1df42988b648083000c009801901ba039c00e805900ba0134283801b0082014a026c00300320074026817300c6000c038404d85d6000c00e827d00be016402e814300c6036c00080a10ba62c645ef8bfc806f007413e8019006e02ac7d98c55002a118474a822f20fe338201bc003003a016402e8037000603b402f810100c6035c0008074806f007413e8019002900760018013003203740e0804d00ba039c00e80ed006e102c04740378006070402e80e706da00dc00180ed020205ea026c003010e017200ec0030382037402e80e706da007402680b7006d01360018013011e037405c81c0803b000c0e080dd00ba039c1b6801d006f073c048401d8006053c7d985050315006600980030032016402f80e70a0e006c026800300b23fac00e808f01ae014407685d505b206b4001805101da3fac047834504fa028406780371859013600c800300ba039c02f81430026090400181c10a52197c00180590026015404c401b8006004c50f80da8033000c00c805900ba017c00e80d7009a03b42ea801b1abe036a026c00300320d1413e805d02860bf41e280eb18660a8c1448025053a065413180e900ee1e3c2918367038900767f5834507021b44026805a8033000c00e816501ae0704073814f00ba017c00c80ed050a023c035c12500260bfc08440198006007406b81c101ce0174092800300ba070406b837900be0064001805f00b202842e9826d00720bf40358ead19be093c07189890cd2096c08681cd1e92446c0a8878e80d7000c17e8059029e30cc31a8160803b000c02e814300be0074001805f00b203b42ea827b00ba050c06880db000226ac0968afe803b0ba413d8c33051200740708215046a0324129828e803b000c02c80a10ba609ec15580e701be03640818091012a007202ac00301c9004e05880038006004c065400380260154001804902a6178c0cc40138026000c13e808900d601543778e950b9e022c15182d1022d01ae364806d00d608aa036c07300aa141c036406b80d60222039c0730111025e1dc8aae8113022402a8003009209d2045c0ad087102265958054810331ac1a2827d07b23fcc1348c7501e60a9c0568d1280ab004c04081af00aa06c41718081002607cc3784055810201540018c5f0026088a040c6c9002603d203ec5690bca298431880bb026101de1448271051d01260ce85f3009206148b8403d97ae1614200803d094d01ce034800280d7121c001405580260152034c27d17ae035484d8573023200b200dc27d068a2f5c067857f0035019e13e8025008e3a54714857f019d018e13e8025008e3a545aa8e2901de083411b405b868a04e42bf8f66805709f4175802b1d820a8c0c480a9015a0654645805707ee33fc2a5405581fa07b2028c23d078a03ac0a585b2809b31ac3c7404184fa0bac0158bff044e15dc0c482c9104e0f3201ec28905020c8a016c217046200f200fca650c7e215c0eb81c30341006e2bc814080270144001827d003600b400f8021001e010400981a903de1794500804d172e19142568ce08027007c02880411276004c001827d003600b40a98021001e24fc2ec86f080a3000c00f8021001e004c13e801b005a24fc0bb8041800609f4158801b8196010449d801f0042000c007801300350106001827d0156375c11f8e42803f0104001827d003e00b40098135037d0106001827d003e00b400986c9008204a405f906c8083007c001827d005a010413a85690b9e0c24364801300e6187c3228055013a01440ae40558c6229241a78111014e04ac702404180061b2413e801f005a004c0f4808a805b0c0c0ce84af1f7d007e016801f07a201040f64051802614142838fb3119e22941b880d2808302ac00184cb1276128c62a8461045e33841fe805108e500b600f83d1015607b4001827d0996128c252828910a5007e016819f0026007c181814f000606945518367043e32ac14381b4805b01040168003002609f400a8986803f007c0654045860617b46558f7f057a022200fc01f0083004c001827d002a24ec00dcff70036283200fc01f000500b6181800304fa173c5958cab037a0af45c7402b831e03da00fc0ab04ca0c5c74a80250512129c02083f70231004e7f5800380c60b44015800309ca008c009819d20ea45fc1058137031a08cc0c881d28027004c001802b00c606c417181ae8027018c0158003022a) (ReplayFast.packedGroup 5 0x1c07380dd00ba002406b8e450002001437785e50612015c04585690502129c1fc8033000e000403e8004801300145f98000800f000c00080050bca022c3778f49025603fc02e833f01ae0c2402b8211007603ec03f8007011e00c400080050bca022c3778f490256044c02140078006035c7f5824b03822c1c04840058026000c00d801300060014073814f0002121c0038c7300d10016001801303820174002808f01ce0024076800b08160372005c003001203b407381c100ba0014047800b01ae056416c9047001a253c048400d8006004c06b81c100b2053c000809b01b614bc009833b04ba01541bc81d503a2041a005c009023a0002004c0130006039c0e0805d000a023c00480dd0016008c6dc400b80020bac11c819a8013000c00980010bda039c02e82fd04d601ec6738159007206ec7e38ab3040200240498064800b000c009814f0016004c001805d001a053c00080e70176003c008850712ee187c00281828023003c0348000801f000c00981c1001a02ec00780dd029e00040998cb4801f004c001800d00ba0004007827d008a00540ac817304b1003e006800300ba03740e0836d0176039c00081cf012208e40fa803e801b000c0a78feb001e00440108079034e049c00640118006003c06b8feb0382039c02e90470006004400780d71fd6070402e80e7029e01aa008c0030026000402e800f01ce053c0b380071316000c073805d1fd6035c0e0826d0249003e00180e705fe02ac000827b04ca299403d8fef16960d5c030811f003e286c165805d012202540af400180060004025805f01ce00d400180130002006402580e70a0e005c06e8021000e0044007801d038209f40248bd701f21004151833302d500763498012801f000c009801701ba039c000804b0a0e0084003800f0d26070200dc04b01ce141c01080070035005e0018001003a025c091801901e21d8c01080db00be005c0128165005227a41c38081079500960098003036e012c073850703e2000c12a401785d2005a00ec07900010036001804b02ca003200dc14f02b900660a7800300260004005c04b01ce141c010800702b90006009800300ba007400581430001002e001800b0032006c06e801d00ba25ac06b8e4501cd006e0098003003a01740a180010006002c00c856b0c62007402e814301ce14a400d86530391006e13e8615016a361427c8fff1a4a06ca000c0010199002e001805d003603740e0801d0286000c005401b8006007402e805f0036000c0488535091e028476e80e68037000c0e0801904e6092c06b801b011d007600c803d000601740e0801d01ba050c597800300ba)) (q (ReplayFast.packedGroup 1 0x142f28009009619ac67a83ff17e6001c0ad80030122049c0db806e800f004c0018001000a001c06e80090096009c0738507009200740e040098006) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2453387 : (runProg 6 (evenMask 217) (s2453387,get4 s2453387 0) p2453387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h64 h90 h100 h105 h106 h112 h120 h122 h123 h125 h181
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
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
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have good : Claims4 f s2453387 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3955 u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1003,Z1748,Z2716⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4033,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 (R u90 Z1252 90) 121),Z2005,Z2858⟩,⟨⟨Z580,Z4133,Z580,Z580⟩,(R u90 Z1414 90),(R (R Z2327 u105 105) u125 125),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u65 Z835 65),Z1561,(R Z2562 u178 178),Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3975,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1069 6),Z1811,Z2758⟩,⟨⟨(R u106 Z451 106),Z4067,(R u106 Z451 106),(R u106 Z451 106)⟩,(R (R u90 Z1317 90) u122 122),(R (R u106 (R Z2164 u105 105) 106) u122 122),(R u120 Z2909 120)⟩,⟨⟨(R Z631 u69 69),Z4152,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1465,(R Z2379 u112 112),(R (R Z3181 u64 64) u190 190)⟩,⟨Z894,Z1581,(R Z2588 u122 122),Z3651⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3995,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1130 7),Z1892,Z2788⟩,⟨⟨Z500,Z4085,Z500,Z500⟩,Z1359,(R (R Z2217 u105 105) u123 123),(R u57 Z2928 57)⟩,⟨(R u7 Z694 7),Z1497,Z2422,(R (R Z3235 u64 64) u191 191)⟩,⟨Z937,Z1617,Z2636,Z3911⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4013,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u120 Z1196 120),(R u70 Z1949 70),Z2824⟩,⟨⟨Z533,(R (R Z4105 u100 100) u112 112),Z533,Z533⟩,Z1393,(R u106 Z2252 106),(R u57 Z3015 57)⟩,⟨Z755,(R u90 Z1525 90),Z2488,Z3297⟩,⟨Z979,(R u65 Z1670 65),Z2663,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3961,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1035,Z1754,Z2733⟩,⟨⟨(R u1 Z370 1),Z4038,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1260 121),(R Z2034 u56 56),(R u120 Z2891 120)⟩,⟨⟨Z609,Z4138,Z609,Z609⟩,Z1418,Z2333,(R u57 Z3111 57)⟩,⟨Z849,Z1565,(R Z2566 u178 178),Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3979,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1086 70),(R Z1825 u164 164),Z2762⟩,⟨⟨(R u106 Z460 106),Z4071,(R u106 Z460 106),(R u106 Z460 106)⟩,(R (R u90 Z1321 90) u122 122),(R (R u106 Z2169 106) u122 122),(R u57 Z2915 57)⟩,⟨⟨(R u70 Z661 70),Z4157,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1476 u125 125),Z2385,Z3198⟩,⟨Z903,Z1585,(R Z2593 u122 122),Z3854⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3999 u112 112),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1146 71),(R Z1902 u69 69),(R u120 Z2793 120)⟩,⟨⟨Z507,(R Z4090 u100 100),Z507,Z507⟩,(R Z1371 u123 123),(R (R Z2222 u105 105) u123 123),(R u57 Z2947 57)⟩,⟨(R u71 Z717 71),Z1510,(R Z2429 u112 112),Z3246⟩,⟨Z947,Z1622,(R Z2644 u123 123),Z3919⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4018,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u120 Z1204 120),Z1958,(R u120 Z2836 120)⟩,⟨⟨(R Z551 u140 140),(R Z4110 u100 100),(R Z551 u140 140),(R Z551 u140 140)⟩,(R u90 Z1402 90),(R (R Z2274 u100 100) u112 112),(R (R Z3074 u64 64) u188 188)⟩,⟨Z777,Z1535,(R u121 Z2516 121),(R u120 Z3305 120)⟩,⟨Z984,(R u65 Z1682 65),Z2677,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3965,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1043,Z1786,Z2742⟩,⟨⟨(R u65 Z405 65),Z4042,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u90 Z1298 90),(R u57 Z2078 57),(R u120 Z2899 120)⟩,⟨⟨Z616,(R Z4142 u112 112),Z616,Z616⟩,Z1426,Z2345,(R u57 Z3118 57)⟩,⟨Z875,Z1570,Z2571,Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3985,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1095 70),Z1869,(R u120 Z2780 120)⟩,⟨⟨Z477,Z4076,Z477,Z477⟩,(R Z1345 u155 155),(R Z2193 u171 171),(R u57 Z2919 57)⟩,⟨⟨(R u70 Z670 70),Z4165,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1480 u125 125),Z2390,(R (R Z3206 u122 122) u125 125)⟩,⟨Z916,(R Z1608 u160 160),(R Z2618 u179 179),Z3898⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4003,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1153 71),(R u6 Z1925 6),Z2804⟩,⟨⟨Z516,Z4095,Z516,Z516⟩,Z1375,Z2230,(R u57 Z3001 57)⟩,⟨(R u71 Z726 71),(R u90 Z1514 90),(R Z2433 u112 112),(R (R Z3259 u123 123) u125 125)⟩,⟨Z952,Z1631,Z2649,(R Z3924 u112 112)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4023,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1229 57),(R u71 Z1993 71),(R u120 Z2840 120)⟩,⟨⟨Z564,(R Z4124 u112 112),Z564,Z564⟩,Z1406,(R Z2300 u173 173),(R (R Z3078 u64 64) u188 188)⟩,⟨Z792,Z1541,(R u121 Z2525 121),Z3318⟩,⟨Z992,Z1696,(R u120 Z2684 120),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3969,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1053 u69 69),(R Z1796 u100 100),(R Z2750 u125 125)⟩,⟨⟨Z421,Z4047,Z421,Z421⟩,(R u90 Z1306 90),(R u106 Z2154 106),(R u120 Z2905 120)⟩,⟨⟨Z625,Z4147,Z625,Z625⟩,(R Z1454 u157 157),Z2363,Z3158⟩,⟨(R u90 Z882 90),Z1575,Z2579,Z3545⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3989,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u70 Z1102 70),Z1884,Z2784⟩,⟨⟨Z484,Z4081,Z484,Z484⟩,Z1349,Z2201,(R u57 Z2924 57)⟩,⟨(R u70 Z677 70),Z1485,Z2401,Z3211⟩,⟨Z929,(R (R Z1613 u64 64) u160 160),Z2623,Z3904⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4009,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1163,(R u70 Z1941 70),Z2819⟩,⟨⟨Z524,Z4100,Z524,Z524⟩,Z1383,Z2240,(R u57 Z3011 57)⟩,⟨(R u71 Z732 71),(R u90 Z1519 90),(R (R Z2458 u64 64) u176 176),Z3291⟩,⟨(R Z975 u148 148),Z1637,Z2656,Z3928⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4027,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1235 57),(R u71 Z2000 71),Z2846⟩,⟨⟨Z576,Z4129,Z576,Z576⟩,Z1410,Z2317,Z3098⟩,⟨(R u65 Z828 65),Z1547,(R u121 Z2532 121),Z3327⟩,⟨Z999,(R u106 Z1727 106),(R Z2697 u100 100),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3956 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1004,Z1749,Z2729⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4034,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1255 121),Z2011,(R u120 Z2886 120)⟩,⟨⟨Z590,Z4134,Z590,Z590⟩,(R u90 Z1415 90),(R (R Z2328 u105 105) u125 125),(R Z3104 u122 122)⟩,⟨(R u65 Z837 65),Z1562,(R Z2563 u178 178),Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3976,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1071 6),(R Z1821 u164 164),Z2759⟩,⟨⟨(R u106 Z454 106),Z4068,(R u106 Z454 106),(R u106 Z454 106)⟩,(R (R u90 Z1318 90) u122 122),(R (R u106 (R Z2166 u105 105) 106) u122 122),(R u120 Z2910 120)⟩,⟨⟨(R Z632 u69 69),Z4153,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1466,Z2382,(R (R Z3182 u64 64) u190 190)⟩,⟨Z898,Z1582,(R Z2589 u122 122),Z3696⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3996,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1139 71),Z1895,(R u120 Z2790 120)⟩,⟨⟨Z503,Z4087,Z503,Z503⟩,Z1360,(R (R Z2219 u105 105) u123 123),(R (R u57 Z2929 57) u185 185)⟩,⟨(R u7 Z695 7),(R Z1506 u26 26),Z2424,(R (R Z3236 u64 64) u191 191)⟩,⟨Z939,Z1618,Z2639,Z3912⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4014,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u120 Z1198 120),(R u70 Z1950 70),(R u120 Z2833 120)⟩,⟨⟨Z537,(R Z4106 u100 100),Z537,Z537⟩,Z1394,(R u106 Z2253 106),Z3052⟩,⟨Z758,(R u90 Z1526 90),(R u57 Z2490 57),(R u120 Z3299 120)⟩,⟨Z980,(R u65 Z1673 65),Z2667,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3962,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1037,Z1772,Z2736⟩,⟨⟨(R u1 Z383 1),Z4039,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u121 Z1261 121),(R u120 Z2040 120),(R u120 Z2892 120)⟩,⟨⟨Z610,Z4139,Z610,Z610⟩,Z1419,Z2337,(R u57 Z3112 57)⟩,⟨Z858,Z1566,(R Z2567 u178 178),Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3980,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1089 70),Z1852,Z2770⟩,⟨⟨(R u106 (R u90 Z463 90) 106),Z4072,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,Z1322,Z2170,(R u57 Z2916 57)⟩,⟨⟨(R u70 Z664 70),Z4159,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1477 u125 125),Z2386,Z3200⟩,⟨Z905,Z1586,Z2594,Z3866⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4000 u112 112),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1148 71),(R Z1904 u69 69),(R u120 Z2794 120)⟩,⟨⟨Z510,Z4092,Z510,Z510⟩,(R Z1372 u123 123),Z2223,(R u57 Z2948 57)⟩,⟨(R u71 Z720 71),Z1511,(R Z2430 u112 112),Z3247⟩,⟨Z948,Z1624,(R Z2645 u123 123),Z3920⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4019,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u120 Z1207 120),(R u7 Z1978 7),(R u120 Z2837 120)⟩,⟨⟨(R Z552 u140 140),(R Z4111 u100 100),(R Z552 u140 140),(R Z552 u140 140)⟩,(R u90 Z1403 90),Z2276,(R (R Z3075 u64 64) u188 188)⟩,⟨(R Z787 u112 112),Z1536,(R u121 Z2519 121),(R u120 Z3308 120)⟩,⟨Z986,(R u65 Z1685 65),(R u120 Z2678 120),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3966,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1045,Z1789,Z2745⟩,⟨⟨(R u65 Z408 65),Z4043,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u90 Z1300 90),(R u57 Z2080 57),(R u120 Z2900 120)⟩,⟨⟨Z618,(R Z4144 u112 112),Z618,Z618⟩,Z1428,(R u106 Z2360 106),(R u57 Z3122 57)⟩,⟨(R u90 Z876 90),Z1571,Z2573,Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3986,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1097 70),Z1880,(R u120 Z2781 120)⟩,⟨⟨Z478,Z4077,Z478,Z478⟩,(R Z1346 u155 155),(R Z2194 u171 171),(R u57 Z2920 57)⟩,⟨⟨(R u70 Z673 70),Z4166,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,Z2392,(R (R Z3207 u122 122) u125 125)⟩,⟨Z925,(R (R Z1609 u64 64) u160 160),(R Z2619 u179 179),Z3900⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4004,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1155 71),(R u70 Z1935 70),Z2806⟩,⟨⟨Z519,Z4096,Z519,Z519⟩,Z1380,Z2231,(R u57 Z3002 57)⟩,⟨(R u71 Z727 71),Z1516,Z2437,(R (R Z3260 u123 123) u125 125)⟩,⟨Z958,Z1634,Z2650,Z3925⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4024 u112 112),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1231 57),(R u71 Z1994 71),(R u120 Z2841 120)⟩,⟨⟨Z566,Z4125,Z566,Z566⟩,Z1407,(R Z2302 u173 173),Z3095⟩,⟨(R u65 Z821 65),Z1543,(R u121 Z2528 121),Z3319⟩,⟨Z993,Z1699,(R u120 Z2686 120),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3970,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1055 u69 69),(R Z1797 u100 100),(R Z2751 u125 125)⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z4063,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,(R u90 Z1307 90),(R u106 Z2156 106),(R u120 Z2906 120)⟩,⟨⟨(R Z627 u69 69),Z4148,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1456,Z2365,Z3176⟩,⟨Z884,Z1576,Z2580,Z3581⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3990,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u70 Z1103 70),Z1886,Z2785⟩,⟨⟨Z490,(R Z4082 u112 112),Z490,Z490⟩,Z1353,Z2203,(R u57 Z2925 57)⟩,⟨(R u70 Z679 70),Z1490,Z2419,(R (R Z3232 u64 64) u191 191)⟩,⟨Z931,Z1614,Z2624,Z3906⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4010,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1174,(R u70 Z1944 70),Z2820⟩,⟨⟨Z525,Z4101,Z525,Z525⟩,Z1384,Z2241,(R u57 Z3012 57)⟩,⟨Z735,(R u90 Z1520 90),(R (R Z2459 u64 64) u176 176),(R u120 Z3292 120)⟩,⟨(R Z976 u148 148),Z1638,Z2657,Z3929⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4029,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 (R u90 Z1246 90) 121),(R u71 Z2002 71),Z2847⟩,⟨⟨Z577,Z4130,Z577,Z577⟩,Z1411,(R (R Z2323 u105 105) u125 125),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u65 Z830 65),Z1549,Z2537,Z3328⟩,⟨Z1000,(R u106 Z1736 106),Z2700,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3959,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1032,Z1751,Z2730⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4035,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1257 121),Z2016,(R u120 Z2887 120)⟩,⟨⟨Z596,Z4135,Z596,Z596⟩,(R u90 Z1416 90),Z2329,(R u57 Z3106 57)⟩,⟨Z840,Z1563,(R Z2564 u178 178),Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3977,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1073 6),(R Z1823 u164 164),Z2760⟩,⟨⟨(R u106 (R u90 Z457 90) 106),(R Z4069 u112 112),(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,(R (R u90 Z1319 90) u122 122),(R (R u106 (R Z2167 u105 105) 106) u122 122),(R u120 Z2911 120)⟩,⟨⟨Z633,Z4155,Z633,Z633⟩,Z1468,Z2383,(R Z3183 u190 190)⟩,⟨Z900,Z1583,(R Z2591 u122 122),Z3817⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3997,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1142 71),(R Z1900 u69 69),(R u120 Z2791 120)⟩,⟨⟨Z504,Z4088,Z504,Z504⟩,Z1365,(R (R Z2220 u105 105) u123 123),(R u121 Z2943 121)⟩,⟨(R Z709 u143 143),(R u90 Z1508 90),Z2425,(R Z3237 u191 191)⟩,⟨Z942,Z1620,(R Z2641 u123 123),Z3914⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4015,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1200,(R u70 Z1951 70),(R u120 Z2834 120)⟩,⟨⟨(R Z549 u140 140),(R Z4107 u100 100),(R Z549 u140 140),(R Z549 u140 140)⟩,Z1395,Z2259,Z3067⟩,⟨Z768,Z1531,(R u57 Z2493 57),(R u120 Z3301 120)⟩,⟨Z981,(R u65 Z1676 65),(R u120 Z2674 120),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3963 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1039,Z1783,Z2738⟩,⟨⟨(R u65 Z396 65),(R Z4040 u112 112),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u90 Z1296 90),(R (R Z2059 u100 100) u112 112),(R u120 Z2894 120)⟩,⟨⟨Z612,(R Z4140 u112 112),Z612,Z612⟩,Z1420,Z2339,(R u57 Z3116 57)⟩,⟨Z872,Z1567,Z2568,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3981,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1091 70),Z1860,Z2771⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z4074,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,(R Z1343 u155 155),(R Z2191 u171 171),(R u57 Z2917 57)⟩,⟨⟨(R u70 Z667 70),Z4160,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1478 u125 125),Z2388,Z3204⟩,⟨Z907,Z1587,(R Z2615 u179 179),Z3868⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4001,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1150 71),Z1905,Z2796⟩,⟨⟨Z512,Z4093,Z512,Z512⟩,(R Z1373 u123 123),Z2228,(R u57 Z2951 57)⟩,⟨(R u71 Z721 71),(R u90 Z1512 90),(R Z2431 u112 112),Z3257⟩,⟨Z950,Z1626,(R Z2646 u123 123),Z3921⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4020 u100 100),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1210,(R u71 Z1988 71),(R u120 Z2838 120)⟩,⟨⟨(R Z553 u140 140),(R Z4112 u100 100),(R Z553 u140 140),(R Z553 u140 140)⟩,(R u90 Z1404 90),(R Z2297 u173 173),(R Z3076 u188 188)⟩,⟨(R Z789 u112 112),Z1538,(R u121 Z2522 121),(R Z3313 u112 112)⟩,⟨Z987,(R Z1687 u105 105),(R u120 Z2680 120),Z3943⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3967,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1048,(R Z1794 u100 100),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z411 65),Z4045,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u90 Z1301 90),(R u57 Z2081 57),(R u120 Z2902 120)⟩,⟨⟨Z619,(R Z4145 u112 112),Z619,Z619⟩,(R Z1450 u157 157),(R u106 Z2361 106),(R u57 Z3123 57)⟩,⟨Z878,Z1572,Z2574,Z3425⟩⟩,⟨⟨⟨Z141,Z3987,Z141,Z141⟩,(R u70 Z1099 70),Z1881,(R u120 Z2782 120)⟩,⟨⟨Z480,(R Z4078 u100 100),Z480,Z480⟩,(R Z1347 u155 155),(R Z2195 u171 171),(R u57 Z2921 57)⟩,⟨⟨(R u70 Z674 70),Z4167,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1483,Z2394,(R (R Z3209 u122 122) u125 125)⟩,⟨Z926,(R (R Z1610 u64 64) u160 160),(R Z2620 u179 179),Z3901⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4005,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1156 71),(R u70 Z1938 70),Z2817⟩,⟨⟨Z521,Z4097,Z521,Z521⟩,Z1381,Z2232,(R u57 Z3003 57)⟩,⟨(R u71 Z729 71),Z1517,Z2439,(R Z3262 u123 123)⟩,⟨Z960,Z1635,Z2651,Z3926⟩⟩,⟨⟨⟨Z315,Z4025,Z315,Z315⟩,(R u57 Z1232 57),(R u71 Z1997 71),Z2843⟩,⟨⟨Z574,Z4126,Z574,Z574⟩,Z1408,Z2304,Z3096⟩,⟨(R u65 Z824 65),Z1544,(R u121 Z2529 121),Z3320⟩,⟨Z995,Z1705,Z2688,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3973,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1056 u69 69),Z1800,(R Z2752 u125 125)⟩,⟨⟨Z448,Z4064,Z448,Z448⟩,(R u90 Z1309 90),(R u106 Z2158 106),(R u120 Z2907 120)⟩,⟨⟨(R Z628 u69 69),Z4150,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1457,(R u106 Z2372 106),(R (R Z3179 u64 64) u190 190)⟩,⟨(R u90 Z886 90),Z1578,Z2583,Z3602⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3991 u100 100),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1105,Z1889,Z2786⟩,⟨⟨Z493,Z4083,Z493,Z493⟩,Z1354,Z2205,(R u57 Z2926 57)⟩,⟨Z682,Z1491,Z2420,(R (R Z3233 u64 64) u191 191)⟩,⟨Z933,Z1615,Z2630,Z3909⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4011,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1187 u56 56),(R u70 Z1946 70),Z2821⟩,⟨⟨Z526,(R Z4103 u100 100),Z526,Z526⟩,Z1385,Z2242,(R u57 Z3013 57)⟩,⟨Z749,Z1522,(R (R Z2460 u64 64) u176 176),Z3294⟩,⟨(R Z977 u148 148),Z1639,Z2661,Z3930⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4030,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 (R u90 Z1249 90) 121),(R u71 Z2003 71),Z2849⟩,⟨⟨Z578,Z4131,Z578,Z578⟩,(R u90 Z1412 90),(R (R Z2325 u105 105) u125 125),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u65 Z832 65),Z1550,Z2541,Z3372⟩,⟨Z1001,(R Z1742 u100 100),Z2703,Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3960,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1034,Z1752,Z2732⟩,⟨⟨Z368,(R Z4036 u100 100),Z368,Z368⟩,(R u121 Z1258 121),Z2022,(R u120 Z2890 120)⟩,⟨⟨Z607,Z4137,Z607,Z607⟩,(R u90 Z1417 90),Z2332,(R u57 Z3110 57)⟩,⟨Z845,Z1564,(R Z2565 u178 178),Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3978,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1077 6),(R Z1824 u164 164),Z2761⟩,⟨⟨(R u90 Z459 90),Z4070,(R u90 Z459 90),(R u90 Z459 90)⟩,(R (R u90 Z1320 90) u122 122),(R (R u106 (R Z2168 u105 105) 106) u122 122),(R u57 Z2914 57)⟩,⟨⟨(R u6 Z647 6),Z4156,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1471,Z2384,(R (R Z3184 u64 64) u190 190)⟩,⟨Z902,Z1584,(R Z2592 u122 122),Z3823⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3998,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1144 71),(R Z1901 u69 69),(R u120 Z2792 120)⟩,⟨⟨Z506,Z4089,Z506,Z506⟩,(R Z1370 u123 123),(R Z2221 u123 123),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R u71 Z714 71),Z1509,Z2427,Z3245⟩,⟨Z945,Z1621,(R Z2642 u123 123),(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4017,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u120 Z1202 120),Z1952,(R u120 Z2835 120)⟩,⟨⟨(R Z550 u140 140),(R Z4108 u100 100),(R Z550 u140 140),(R Z550 u140 140)⟩,(R Z1399 u26 26),(R u106 Z2265 106),(R (R Z3073 u64 64) u188 188)⟩,⟨Z771,Z1534,(R u57 Z2499 57),Z3303⟩,⟨Z982,(R u65 Z1679 65),Z2675,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3964 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1041,Z1784,Z2739⟩,⟨⟨(R u65 Z399 65),Z4041,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u90 Z1297 90),(R u57 Z2076 57),(R u120 Z2896 120)⟩,⟨⟨Z613,(R Z4141 u112 112),Z613,Z613⟩,Z1421,Z2343,(R u57 Z3117 57)⟩,⟨(R u90 Z873 90),Z1569,Z2570,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3982,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1093 70),Z1866,(R Z2779 u56 56)⟩,⟨⟨Z474,Z4075,Z474,Z474⟩,(R Z1344 u155 155),(R Z2192 u171 171),(R u57 Z2918 57)⟩,⟨⟨(R u70 Z668 70),Z4161,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1479 u125 125),Z2389,(R (R Z3205 u122 122) u125 125)⟩,⟨Z913,Z1593,(R Z2616 u179 179),Z3897⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4002,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1152 71),(R u6 Z1921 6),Z2797⟩,⟨⟨Z513,(R Z4094 u112 112),Z513,Z513⟩,(R Z1374 u123 123),Z2229,(R u57 Z3000 57)⟩,⟨(R u71 Z723 71),(R u90 Z1513 90),(R Z2432 u112 112),(R (R Z3258 u123 123) u125 125)⟩,⟨Z951,Z1628,Z2647,Z3922⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4022,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1216,(R u71 Z1991 71),(R u120 Z2839 120)⟩,⟨⟨Z556,Z4123,Z556,Z556⟩,(R u90 Z1405 90),(R Z2299 u173 173),(R (R Z3077 u64 64) u188 188)⟩,⟨(R Z791 u112 112),Z1540,(R u121 Z2523 121),Z3317⟩,⟨Z988,Z1693,Z2682,Z3944⟩⟩⟩,⟨⟨⟨⟨Z35,Z3968,Z35,Z35⟩,(R Z1051 u69 69),(R Z1795 u100 100),(R Z2748 u125 125)⟩,⟨⟨(R Z417 u105 105),Z4046,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u90 Z1303 90),(R u57 Z2083 57),(R u120 Z2903 120)⟩,⟨⟨Z622,(R Z4146 u112 112),Z622,Z622⟩,(R Z1451 u157 157),(R u106 Z2362 106),(R u57 Z3124 57)⟩,⟨(R u90 Z880 90),Z1573,Z2577,Z3427⟩⟩,⟨⟨⟨Z161,Z3988,Z161,Z161⟩,(R u70 Z1100 70),Z1883,(R u120 Z2783 120)⟩,⟨⟨Z481,Z4080,Z481,Z481⟩,(R Z1348 u155 155),(R Z2196 u171 171),(R u57 Z2922 57)⟩,⟨(R u70 Z676 70),Z1484,Z2398,(R Z3210 u122 122)⟩,⟨Z928,(R (R Z1612 u64 64) u160 160),Z2621,Z3902⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4006,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1158,(R u70 Z1940 70),Z2818⟩,⟨⟨Z522,Z4099,Z522,Z522⟩,Z1382,Z2233,(R u57 Z3010 57)⟩,⟨(R u71 Z730 71),(R u90 Z1518 90),(R (R Z2456 u64 64) u176 176),(R (R Z3263 u123 123) u125 125)⟩,⟨Z963,Z1636,Z2655,Z3927⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4026,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1234 57),(R u71 Z1999 71),Z2845⟩,⟨⟨Z575,Z4127,Z575,Z575⟩,Z1409,Z2306,Z3097⟩,⟨(R u65 Z826 65),Z1545,(R u121 Z2531 121),Z3321⟩,⟨Z998,(R u106 Z1724 106),(R u120 Z2691 120),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3974,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1057,Z1801,Z2753⟩,⟨⟨(R u90 Z450 90),(R Z4065 u100 100),(R u90 Z450 90),(R u90 Z450 90)⟩,(R u90 Z1312 90),(R u106 Z2161 106),(R u120 Z2908 120)⟩,⟨⟨(R Z630 u69 69),Z4151,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1462,(R u106 Z2374 106),(R (R Z3180 u64 64) u190 190)⟩,⟨(R u90 Z889 90),Z1579,Z2586,Z3613⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3992 u100 100),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1129 7),Z1890,Z2787⟩,⟨⟨Z495,Z4084,Z495,Z495⟩,Z1356,Z2214,(R u57 Z2927 57)⟩,⟨Z686,Z1496,Z2421,(R (R Z3234 u64 64) u191 191)⟩,⟨Z935,Z1616,Z2633,Z3910⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4012,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u120 Z1193 120),(R u70 Z1947 70),Z2823⟩,⟨⟨Z527,(R Z4104 u100 100),Z527,Z527⟩,Z1392,Z2243,(R u57 Z3014 57)⟩,⟨Z752,Z1523,(R (R Z2461 u64 64) u176 176),(R u120 Z3295 120)⟩,⟨Z978,(R u1 Z1644 1),Z2662,Z3933⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4031,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 (R u90 Z1251 90) 121),(R u71 Z2004 71),Z2850⟩,⟨⟨Z579,(R Z4132 u112 112),Z579,Z579⟩,(R u90 Z1413 90),(R Z2326 u125 125),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u65 Z834 65),Z1553,Z2554,Z3373⟩,⟨Z1002,Z1746,Z2704,Z3954⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2453387 ok2453387)
