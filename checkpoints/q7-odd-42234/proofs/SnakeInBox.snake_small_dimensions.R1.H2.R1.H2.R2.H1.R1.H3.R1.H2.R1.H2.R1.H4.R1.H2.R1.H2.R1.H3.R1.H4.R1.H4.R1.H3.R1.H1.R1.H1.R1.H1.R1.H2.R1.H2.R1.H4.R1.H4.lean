import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2464817 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 901214) (lf 155653) (lf 155653)) (node (lf 88255274414894044026257412) (lf 136352864600136) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 7084401006900703232156) (lf 2072795)) (node (node (lf 647199) (lf 3260721) (lf 647199) (lf 647199)) (lf 102816082649251) (lf 55530236715075) (lf 486445941139456036)) (node (node (lf 5838675991) (lf 15704342533) (lf 5838675991) (lf 5838675991)) (lf 132503030849705) (lf 58829979639883) (lf 61030076801067)) (node (node (lf 1286293) (lf 16644186232) (lf 1286293) (lf 1286293)) (lf 106115288703145) (lf 132505178579145) (lf 7449960495))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 2751782947) (lf 128657491050586) (lf 2751782947) (lf 2751782947)) (lf 516127) (lf 6376087639)) (node (node (lf 401425) (lf 3195211) (lf 401425) (lf 401425)) (lf 7315365933) (lf 125907840344261) (lf 7449665575)) (node (node (lf 252219172996694036) (lf 12080701492) (lf 252219172996694036) (lf 252219172996694036)) (lf 417811) (lf 1679437) (lf 62129722712109)) (node (node (lf 12819112095) (lf 98967321215016) (lf 12819112095) (lf 12819112095)) (lf 34638576115755) (lf 5704925204) (lf 508967238281003056))) (node (node (node (lf 1368199) (lf 3326221) (lf 1368199) (lf 1368199)) (lf 26940786647049) (lf 106115691323553) (lf 1827025)) (node (node (lf 10403094675) (lf 3342701) (lf 10403094675) (lf 10403094675)) (lf 7449485359) (lf 98530627489893313900199942) (lf 7047028777)) (node (node (lf 7969822190145161576584) (lf 15704580202) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103366241058964) (lf 1695823) (lf 139104396091627)) (node (node (lf 10805829785) (lf 117659824472116) (lf 10805829785) (lf 10805829785)) (lf 68723839311931) (lf 14564384919) (lf 132506789224625))) (node (node (node (lf 368669) (lf 3277083) (lf 368669) (lf 368669)) (lf 8560118009301034123428) (lf 4765294659) (lf 7181475939)) (node (node (lf 117108257235091) (lf 12080021509) (lf 117108257235091) (lf 117108257235091)) (lf 16040583343) (lf 468418346611146760) (lf 128108474212521)) (node (node (lf 837756402579759250) (lf 12886089792) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120639541) (lf 14966972615) (lf 9298240007368016167084)) (node (node (lf 11208532131) (lf 138550948364346) (lf 11208532131) (lf 11208532131)) (lf 106115557187765) (lf 16711885001) (lf 16712016057)))) (node (node (node (node (lf 548899) (lf 141304224751857) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 125358553464916) (lf 99517413499043) (lf 99517413499043)) (lf 1564735) (lf 14698586269)) (node (node (lf 1433745) (lf 3277117) (lf 1433745) (lf 1433745)) (lf 837765199746654370) (lf 55530505183301) (lf 128108474179749)) (node (node (lf 118207768879251) (lf 16643981317) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607917) (lf 12175328519692063703115) (lf 131407546245323)) (node (node (lf 2214846487) (lf 98966247473176) (lf 2214846487) (lf 2214846487)) (lf 136901614280873) (lf 5839167571) (lf 909359))) (node (node (node (lf 565253) (lf 3260675) (lf 565253) (lf 565253)) (node (lf 335911) (lf 128658162139236) (lf 335911) (lf 335911)) (lf 105565935583390) (lf 6376054863)) (node (node (lf 1450129) (lf 3178833) (lf 1450129) (lf 1450129)) (lf 15906218155) (lf 8412634141899923931268) (lf 60480119423014)) (node (node (lf 88520954929301) (lf 12886007872) (lf 88520954929301) (lf 88520954929301)) (lf 33538661834773) (lf 7315529805) (lf 68726792478797)) (node (node (lf 12819095703) (lf 116559507521576) (lf 12819095703) (lf 12819095703)) (lf 270248416591036442) (lf 14564368581) (lf 141303419363565))) (node (node (node (lf 79791760533807327459983364) (lf 3260687) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3837174995301750325256) (lf 141300197728433) (lf 14966988961)) (node (node (lf 29138736029715) (lf 3219847) (lf 29138736029715) (lf 29138736029715)) (lf 4228243495) (lf 118211393151171) (lf 66527500738633)) (node (node (lf 50031738740763) (lf 16644104312) (lf 50031738740763) (lf 50031738740763)) (lf 4228276247) (lf 5302214727) (lf 130307900350669)) (node (node (lf 12953329821) (lf 131953475846196) (lf 12953329821) (lf 12953329821)) (lf 68723570860077) (lf 136903762043093) (lf 9445818464107209818288))) (node (node (node (lf 1286289) (lf 3277089) (lf 1286289) (lf 1286289)) (lf 8560118009301034107016) (lf 5033746499) (lf 811075)) (node (node (lf 117108525703317) (lf 12885426181) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446959) (lf 128107132035269) (lf 136904835670185)) (node (node (lf 4093878299) (lf 14228267092) (lf 4093878299) (lf 4093878299)) (lf 3825541145) (lf 1712209) (lf 9298240007367613317292)) (node (node (lf 1351717) (lf 119859653066816) (lf 1351717) (lf 1351717)) (lf 103916399665325) (lf 9150562459341049888920) (lf 1153058409375531192)))) (node (node (node (node (lf 1597573) (lf 141304224686273) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 138552693194836) (lf 125905692598437) (lf 125905692598437)) (lf 4362592287) (lf 2072789)) (node (node (lf 1695879) (lf 3195205) (lf 1695879) (lf 1695879)) (lf 3020251173) (lf 97926681079912863791333380) (lf 1062977070777794724)) (node (node (lf 963857191877664902) (lf 1187847) (lf 963857191877664902) (lf 963857191877664902)) (lf 8855301943827497320592) (lf 129207314784459) (lf 130857723322538)) (node (node (lf 4228112411) (lf 116558433779736) (lf 4228112411) (lf 4228112411)) (lf 136902151184537) (lf 6107619411) (lf 131957436268718))) (node (node (node (lf 1613957) (lf 3178761) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 131957099724906) (lf 96218610196643) (lf 96218610196643)) (lf 292768064666533936) (lf 14967070927)) (node (node (lf 1812111379) (lf 3162463) (lf 1812111379) (lf 1812111379)) (lf 12684992677) (lf 1630279) (lf 8121032805)) (node (node (lf 101715631349909) (lf 14228185172) (lf 101715631349909) (lf 101715631349909)) (lf 270246767524986900) (lf 1679563) (lf 62129722662957)) (node (node (lf 1318945) (lf 128654135607336) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 52232641470535) (lf 132507192074449))) (node (node (node (lf 7379382255801213173892) (lf 3227925) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 101716705222821) (lf 141300197630113) (lf 1777825)) (node (node (lf 29139004497941) (lf 139269) (lf 29139004497941) (lf 29139004497941)) (lf 11879702695) (lf 963883583311200390) (lf 66528037642281)) (node (node (lf 10404369013426366930962) (lf 10201735192) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 34088618967062) (lf 7449731143) (lf 139104396091621)) (node (node (lf 2617548835) (lf 109963645616186) (lf 2617548835) (lf 2617548835)) (lf 68723839311925) (lf 14564384921) (lf 811059))) (node (node (node (lf 1417373) (lf 3309861) (lf 1417373) (lf 1417373)) (lf 10994520702001000833058) (lf 6644392003) (lf 1876069)) (node (node (lf 7822122132367603810436) (lf 14227767301) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 62126769446953) (lf 8560262142083443769540) (lf 1117020815994978472)) (node (node (lf 10805813403) (lf 14630920282) (lf 10805813403) (lf 10805813403)) (lf 35737953542169) (lf 12396576851988690042896) (lf 62129856929871)) (node (node (lf 29140078338083) (lf 136352327729216) (lf 29140078338083) (lf 29140078338083)) (lf 139100906021021) (lf 51683154018330) (lf 1024060)))) (node (node (node (node (lf 1335443) (lf 17249018049) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 131955757547606) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 516155) (lf 16980287693)) (node (node (lf 927837191354318982) (lf 3211591) (lf 927837191354318982) (lf 927837191354318982)) (lf 4094042157) (lf 117111747289283) (lf 7449944103)) (node (node (lf 31337759301653) (lf 10201653272) (lf 31337759301653) (lf 31337759301653)) (lf 3557187619) (lf 129207314768067) (lf 1941613)) (node (node (lf 6375858207) (lf 128653061865496) (lf 6375858207) (lf 6375858207)) (lf 1116994424494424216) (lf 6107586579) (lf 62129856946281))) (node (node (node (lf 319495) (lf 3195149) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 138554572243056) (lf 1384489) (lf 1384489)) (lf 106115691421881) (lf 122610245099727)) (node (node (lf 5570224147) (lf 3342687) (lf 5570224147) (lf 5570224147)) (lf 1433647) (lf 5302198343) (lf 7584161865)) (node (node (lf 6789122479188201341064) (lf 14630838362) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973625493) (lf 15906513101) (lf 68726792429613)) (node (node (lf 10625612834976808796176) (lf 102266661453876) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 103366643761306) (lf 51682885648454) (lf 132507057856689))) (node (node (node (lf 630801) (lf 3277079) (lf 630801) (lf 630801)) (lf 128104447385737) (lf 9445602264933595480224) (lf 17248755873)) (node (node (lf 83417800140907063963435012) (lf 10200743941) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819226795) (lf 468418346611163204) (lf 132506789388489)) (node (node (lf 120409073885339) (lf 12080783412) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 16040730831) (lf 139104396091565)) (node (node (lf 2886000675) (lf 125356808634426) (lf 2886000675) (lf 2886000675)) (lf 68723570810909) (lf 14564368537) (lf 2031830))) (node (node (node (lf 253969) (lf 3309867) (lf 253969) (lf 253969)) (lf 129204361732267) (lf 13624729795) (lf 59930430971973)) (node (node (lf 1677910035) (lf 14630469637) (lf 1677910035) (lf 1677910035)) (lf 91882494649641645356941328) (lf 8560262142083443769480) (lf 61030211084331)) (node (node (lf 10805813397) (lf 15704662122) (lf 10805813397) (lf 10805813397)) (lf 66524279119897) (lf 14027448521) (lf 7584211023)) (node (node (lf 55528894308389) (lf 119860189937736) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472877) (lf 14698504347) (lf 17249050813))))) (node (node (node (node (node (lf 286725) (lf 901182) (lf 286725) (lf 286725)) (node (lf 95119098552483) (lf 138551887888456) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401632412) (lf 1794205)) (node (node (lf 647215) (lf 3309873) (lf 647215) (lf 647215)) (lf 129204361715875) (lf 46734412128323) (lf 468429893160960036)) (node (node (lf 5838659603) (lf 15704563818) (lf 5838659603) (lf 5838659603)) (lf 132504104607919) (lf 58829979607107) (lf 495455339820105802)) (node (node (lf 1548445) (lf 16912449553) (lf 1548445) (lf 1548445)) (lf 106115288703129) (lf 16174948557) (lf 7449960527))) (node (node (node (lf 73733) (lf 3195139) (lf 73733) (lf 73733)) (node (lf 2751782947) (lf 131956025983066) (lf 2751782947) (lf 2751782947)) (lf 106115691405487) (lf 52232909938719)) (node (node (lf 663569) (lf 3244363) (lf 663569) (lf 663569)) (lf 11879686315) (lf 125908377215173) (lf 60480119652422)) (node (node (lf 252215324504653832) (lf 12482723847) (lf 252215324504653832) (lf 252215324504653832)) (lf 3959840803) (lf 5167996997) (lf 68726792478821)) (node (node (lf 10671579287) (lf 102265856147496) (lf 10671579287) (lf 10671579287)) (lf 34638576115739) (lf 46734747664404) (lf 508967238012370992))) (node (node (node (lf 1630343) (lf 3162383) (lf 1630343) (lf 1630343)) (lf 2066251531580122365960) (lf 141300197744817) (lf 2105567)) (node (node (lf 10403111059) (lf 3285391) (lf 10403111059) (lf 10403111059)) (lf 3154468903) (lf 113812943986883) (lf 66528037642341)) (node (node (lf 7969822190145161560200) (lf 16107044871) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163456660) (lf 5436465223) (lf 132507057873101)) (node (node (lf 12953329823) (lf 119858847760436) (lf 12953329823) (lf 12953329823)) (lf 33539064504365) (lf 999917878962077846) (lf 9445818464107210014928))) (node (node (node (lf 630813) (lf 3178785) (lf 630813) (lf 630813)) (lf 8560081976655523119240) (lf 5033730115) (lf 6778806339)) (node (node (lf 99516339626131) (lf 12080685108) (lf 99516339626131) (lf 99516339626131)) (lf 8781505959783715651750) (lf 128106595147973) (lf 136905372803273)) (node (node (lf 981871590655615122) (lf 13422362641) (lf 981871590655615122) (lf 981871590655615122)) (lf 4362543145) (lf 16040714439) (lf 8855504637150434525356)) (node (node (lf 11476967587) (lf 109964048269376) (lf 11476967587) (lf 11476967587)) (lf 106115557187757) (lf 14564270233) (lf 16711884985)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249050873) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692565667) (lf 128657088397396) (lf 125905692565667) (lf 125905692565667)) (lf 4362592315) (lf 16980336845)) (node (node (lf 1695889) (lf 3309885) (lf 1695889) (lf 1695889)) (lf 1053937981860438178) (lf 55531042054213) (lf 130307497435301)) (node (node (lf 118208171548823) (lf 16644087928) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607913) (lf 113813212455107) (lf 130307900137643)) (node (node (lf 4228128799) (lf 102264782405656) (lf 4228128799) (lf 4228128799)) (lf 136901614280857) (lf 6107603027) (lf 132507192090831))) (node (node (node (lf 1122437) (lf 3285391) (lf 1122437) (lf 1122437)) (node (lf 3154436131) (lf 131956697071716) (lf 3154436131) (lf 3154436131)) (lf 105565935485086) (lf 6376054815)) (node (node (lf 1712273) (lf 3211601) (lf 1712273) (lf 1712273)) (lf 11879686309) (lf 8412670170696942895236) (lf 60479716769830)) (node (node (lf 84122774184073) (lf 13422362631) (lf 84122774184073) (lf 84122774184073)) (lf 29140480991253) (lf 7315497029) (lf 68726792478765)) (node (node (lf 14966579351) (lf 117659019165736) (lf 14966579351) (lf 14966579351)) (lf 279255615845777434) (lf 14295802005) (lf 132507192107217))) (node (node (node (lf 79791760605864921497911300) (lf 3293455) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3837174995301750308872) (lf 141300197728417) (lf 17248805025)) (node (node (lf 46730922074131) (lf 57349) (lf 46730922074131) (lf 46730922074131)) (lf 7449468967) (lf 927851487757353094) (lf 66527500738601)) (node (node (lf 50031738707987) (lf 16912449543) (lf 50031738707987) (lf 50031738707987)) (lf 3422871575) (lf 6375989323) (lf 130307900350637)) (node (node (lf 12953329817) (lf 136351522422836) (lf 12953329817) (lf 12953329817)) (lf 68723570860061) (lf 119311441764505) (lf 9445818464106941382832))) (node (node (node (lf 1679505) (lf 3178789) (lf 1679505) (lf 1679505)) (lf 1400875) (lf 5570617411) (lf 811043)) (node (node (lf 117110136316053) (lf 12885991488) (lf 117110136316053) (lf 117110136316053)) (lf 35737416605737) (lf 128107668906181) (lf 1117024664621449416)) (node (node (lf 2214830101) (lf 14362001425) (lf 2214830101) (lf 2214830101)) (lf 8120639529) (lf 62127843434573) (lf 1957999)) (node (node (lf 24741763391523) (lf 125357211287616) (lf 24741763391523) (lf 24741763391523)) (lf 103916399665309) (lf 1794139) (lf 2072701)))) (node (node (node (node (lf 1204359) (lf 17249050817) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 119861129461846) (lf 125906229469349) (lf 125906229469349)) (lf 532543) (lf 1745053)) (node (node (lf 1433759) (lf 3227973) (lf 1433759) (lf 1433759)) (lf 4094009387) (lf 112713432342723) (lf 127558718357668)) (node (node (lf 963857191810515078) (lf 1105937) (lf 963857191810515078) (lf 963857191810515078)) (lf 8855301943827497287824) (lf 120410416439491) (lf 1071986469458493610)) (node (node (lf 6375596059) (lf 117657945423896) (lf 6375596059) (lf 6375596059)) (lf 136901614182553) (lf 5839151171) (lf 131957436039342))) (node (node (node (lf 1105927) (lf 3211529) (lf 1105927) (lf 1105927)) (node (lf 92370185240710) (lf 136355146301546) (lf 92370185240710) (lf 92370185240710)) (lf 292768064666533920) (lf 14967070879)) (node (node (lf 3422724115) (lf 3211615) (lf 3422724115) (lf 3422724115)) (lf 15906218149) (lf 47833655337027) (lf 7047258185)) (node (node (lf 101715094446217) (lf 14362001415) (lf 101715094446217) (lf 101715094446217)) (lf 252230719546621972) (lf 15906480331) (lf 68727060930637)) (node (node (lf 35736342749209) (lf 131952670539816) (lf 35736342749209) (lf 35736342749209)) (lf 104466222637226) (lf 52232641470487) (lf 132507192074417))) (node (node (node (lf 7379454313395251101828) (lf 3277077) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 97318121808009) (lf 7121298999747529801888) (lf 2105553)) (node (node (lf 46731190542357) (lf 1187845) (lf 46731190542357) (lf 46731190542357)) (lf 12819243183) (lf 1646665) (lf 62129453998121)) (node (node (lf 102815008792731) (lf 11274616849) (lf 102815008792731) (lf 102815008792731)) (lf 30789681332246) (lf 7449862223) (lf 132507057823949)) (node (node (lf 2885984291) (lf 116560715481146) (lf 2885984291) (lf 2885984291)) (lf 68723839311917) (lf 119311441666201) (lf 679987))) (node (node (node (lf 1679517) (lf 3162411) (lf 1679517) (lf 1679517)) (lf 10994736874783114616866) (lf 3615931174303144902723) (lf 59930162520133)) (node (node (lf 7822230220957683957892) (lf 14228168788) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 91880723694654925561987088) (lf 7969930299079227113608) (lf 1117024664621220008)) (node (node (lf 10537361557) (lf 15301640209) (lf 10537361557) (lf 10537361557)) (lf 66524816023605) (lf 12396716465226540220432) (lf 925807)) (node (node (lf 55528894275619) (lf 138551351017536) (lf 55528894275619) (lf 55528894275619)) (lf 106115557138605) (lf 50033282596890) (lf 8389492796)))) (node (node (node (node (lf 1597587) (lf 17248952513) (lf 1597587) (lf 1597587)) (node (lf 8412526037914533249156) (lf 136353804124246) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4228341807) (lf 16980287645)) (node (node (lf 1187857) (lf 3227975) (lf 1187857) (lf 1187857)) (lf 7315267629) (lf 125907840311491) (lf 7449894983)) (node (node (lf 18143619768329) (lf 11274616839) (lf 18143619768329) (lf 18143619768329)) (lf 3557187603) (lf 981897982156300482) (lf 62129722712165)) (node (node (lf 3468267126628559306774) (lf 131951596797976) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 1116998273120665752) (lf 1744981) (lf 62129722695761))) (node (node (node (lf 581639) (lf 3244301) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 138555109113976) (lf 26940786663461) (lf 26940786663461)) (lf 106115691389105) (lf 122610245099679)) (node (node (lf 3422773267) (lf 3178861) (lf 3422773267) (lf 3422773267)) (lf 3288719403) (lf 5839069255) (lf 7584161833)) (node (node (lf 7969714099905612644488) (lf 15301640199) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366442524836) (lf 1679557) (lf 110016382146554406048989228)) (node (node (lf 106113677910173) (lf 105565196386356) (lf 106113677910173) (lf 106113677910173)) (lf 104466155389082) (lf 51682885648406) (lf 132507057660081))) (node (node (node (lf 237573) (lf 3162395) (lf 237573) (lf 237573)) (lf 101716705222793) (lf 9445602264933327044768) (lf 17248690337)) (node (node (lf 83418980732527781374738436) (lf 10201636888) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452267) (lf 360328107062231048) (lf 132506789388457)) (node (node (lf 102815008776339) (lf 12482723857) (lf 102815008776339) (lf 102815008776339)) (lf 4362543157) (lf 13893198023) (lf 139104127590605)) (node (node (lf 3422871587) (lf 128655343566906) (lf 3422871587) (lf 3422871587)) (lf 95507501207548606221221916) (lf 136903762026697) (lf 2039929))) (node (node (node (lf 385041) (lf 3178801) (lf 385041) (lf 385041)) (lf 102815948431523) (lf 111063963566275) (lf 59930430971941)) (node (node (lf 47830433718291) (lf 14630821978) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783085) (lf 8560262142083443753096) (lf 59930565173323)) (node (node (lf 12684894365) (lf 16107044881) (lf 12684894365) (lf 12684894365)) (lf 66524816023593) (lf 132505178595529) (lf 7584210991)) (node (node (lf 55528894341157) (lf 125357748158536) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472861) (lf 122060489179290) (lf 16980484285))))) (node (node (node (node (node (lf 286739) (lf 770110) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 117661971955796) (lf 99517145063587) (lf 99517145063587)) (lf 9298010295745849426076) (lf 14698586317)) (node (node (lf 9961593105864873607174) (lf 3178813) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167055019) (lf 55531042021443) (lf 486445941139210276)) (node (node (lf 5838725143) (lf 16107044869) (lf 5838725143) (lf 5838725143)) (lf 106114751766697) (lf 12175256455500821782594) (lf 495455339820105770)) (node (node (lf 1302559) (lf 16912621692) (lf 1302559) (lf 1302559)) (lf 136902151184565) (lf 16174948553) (lf 7449960495))) (node (node (node (lf 172037) (lf 3219847) (lf 172037) (lf 172037)) (node (lf 3154452519) (lf 136354072559706) (lf 3154452519) (lf 3154452519)) (lf 106115691405471) (lf 6376087631)) (node (node (lf 1187977) (lf 3293515) (lf 1187977) (lf 1187977)) (lf 11611234469) (lf 125908377247941) (lf 60480119652390)) (node (node (lf 252219172996694024) (lf 12483354682) (lf 252219172996694024) (lf 252219172996694024)) (lf 3959840787) (lf 7315497035) (lf 59930565189709)) (node (node (lf 12819095707) (lf 105564391079976) (lf 12819095707) (lf 12819095707)) (lf 279256166205636650) (lf 46734747664404) (lf 508966138500743216))) (node (node (node (lf 40134926082057) (lf 3211535) (lf 40134926082057) (lf 40134926082057)) (lf 3837174995301750325284) (lf 106115557171377) (lf 1826977)) (node (node (lf 84672462880915) (lf 3252619) (lf 84672462880915) (lf 84672462880915)) (lf 4228243499) (lf 118210990497987) (lf 62129454227529)) (node (node (lf 1269787) (lf 16107233392) (lf 1269787) (lf 1269787)) (lf 4228325415) (lf 6376005711) (lf 132507057873069)) (node (node (lf 106113677893785) (lf 125356405981236) (lf 106113677893785) (lf 106113677893785)) (lf 33539064504349) (lf 14564384981) (lf 9445818464107210014896))) (node (node (node (lf 630829) (lf 3211553) (lf 630829) (lf 630829)) (lf 8560118005452542083208) (lf 5570601027) (lf 6778806307)) (node (node (lf 117110136283283) (lf 12482723845) (lf 117110136283283) (lf 117110136283283)) (lf 1450033) (lf 110514274869385) (lf 136905372803241)) (node (node (lf 1286173) (lf 13422960712) (lf 1286173) (lf 1286173)) (lf 4362543129) (lf 16040845519) (lf 9298240007368015970476)) (node (node (lf 11476983971) (lf 116561118134336) (lf 11476983971) (lf 11476983971)) (lf 106115557187741) (lf 16711884953) (lf 141303956185273)))) (node (node (node (node (lf 1204357) (lf 141304224751809) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 131955623329876) (lf 125906229436579) (lf 125906229436579)) (lf 4362592315) (lf 16980336797)) (node (node (lf 1302663) (lf 3350935) (lf 1302663) (lf 1302663)) (lf 1053944579064422562) (lf 55531042086981) (lf 129757943210180)) (node (node (lf 711652314142883974) (lf 16912449541) (lf 711652314142883974) (lf 711652314142883974)) (lf 7084346957107568115856) (lf 129206509478091) (lf 131407411765419)) (node (node (lf 6375612447) (lf 105563317338136) (lf 6375612447) (lf 6375612447)) (lf 106115288604825) (lf 5704933443) (lf 132507192090799))) (node (node (node (lf 1220741) (lf 3326211) (lf 1220741) (lf 1220741)) (node (lf 319523) (lf 136354743648356) (lf 319523) (lf 319523)) (lf 105015844126878) (lf 12913148743045081579550)) (node (node (lf 1204243) (lf 3244369) (lf 1204243) (lf 1204243)) (lf 12685025453) (lf 8412670172895966150788) (lf 1908841)) (node (node (lf 101715094462613) (lf 13422878792) (lf 101715094462613) (lf 101715094462613)) (lf 33538661720085) (lf 14027432139) (lf 68727060930661)) (node (node (lf 14966841503) (lf 119858042454056) (lf 14966841503) (lf 14966841503)) (lf 105016045559979) (lf 118761551593620) (lf 132507192107185))) (node (node (node (lf 110512261243017) (lf 3326223) (lf 110512261243017) (lf 110512261243017)) (lf 97318121824421) (lf 106115288670369) (lf 1777873)) (node (node (lf 46731190509587) (lf 1105925) (lf 46731190509587) (lf 46731190509587)) (lf 7449600047) (lf 963880284776317062) (lf 57731139051561)) (node (node (lf 10404224882845128286226) (lf 16912539772) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228177943) (lf 7449731147) (lf 139104127639757)) (node (node (lf 7084274890716363292816) (lf 138550545711156) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738221977645) (lf 14564384969) (lf 9445818463007429755056))) (node (node (node (lf 1286277) (lf 3195173) (lf 1286277) (lf 1286277)) (lf 58827831894059) (lf 6644359235) (lf 7181459523)) (node (node (lf 117110136348821) (lf 13422362629) (lf 117110136348821) (lf 117110136348821)) (lf 62125695672361) (lf 128106595131529) (lf 1117024664621449384)) (node (node (lf 4093911069) (lf 14362484822) (lf 4093911069) (lf 4093911069)) (lf 8120639513) (lf 62127843434569) (lf 7584211051)) (node (node (lf 29139809902627) (lf 128655746220096) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021045) (lf 51683154083914) (lf 1024108)))) (node (node (node (node (lf 1335431) (lf 17249018097) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 125358687682646) (lf 125906229502117) (lf 125906229502117)) (lf 4362592303) (lf 2072781)) (node (node (lf 1695903) (lf 3293509) (lf 1695903) (lf 1695903)) (lf 7315234859) (lf 117111478853827) (lf 129757741613220)) (node (node (lf 1253401) (lf 1187975) (lf 1253401) (lf 1253401)) (lf 434227) (lf 129206509461699) (lf 129758144315562)) (node (node (lf 4228112407) (lf 119856968712216) (lf 4228112407) (lf 4228112407)) (lf 864792845361676440) (lf 5839151123) (lf 131407344681134))) (node (node (node (lf 73735) (lf 3227913) (lf 73735) (lf 73735)) (node (lf 95668787273862) (lf 138554169589866) (lf 95668787273862) (lf 95668787273862)) (lf 292768064398032928) (lf 14967038159)) (node (node (lf 5570207763) (lf 3277151) (lf 5570207763) (lf 5570207763)) (lf 15906349229) (lf 4899528771) (lf 7047258153)) (node (node (lf 119309428007061) (lf 14362402902) (lf 119309428007061) (lf 119309428007061)) (lf 270245118056103956) (lf 14027432133) (lf 68727060930605)) (node (node (lf 35736342732825) (lf 136350717116456) (lf 35736342732825) (lf 35736342732825)) (lf 104466222637210) (lf 47834326425623) (lf 141303419347177))) (node (node (node (lf 237585) (lf 3211543) (lf 237585) (lf 237585)) (lf 128104984289445) (lf 9445602264933595545776) (lf 1712289)) (node (node (lf 46732801155093) (lf 1089553) (lf 46732801155093) (lf 46732801155093)) (lf 16040468655) (lf 44535120453701) (lf 66527500509225)) (node (node (lf 102814874558611) (lf 11275477032) (lf 102814874558611) (lf 102814874558611)) (lf 34088618868758) (lf 14027448523) (lf 132507057823917)) (node (node (lf 3422855203) (lf 117660227125306) (lf 3422855203) (lf 3422855203)) (lf 68723839311901) (lf 14564368585) (lf 6577340466))) (node (node (node (lf 1679533) (lf 3195179) (lf 1679533) (lf 1679533)) (lf 10994736881380318609451) (lf 13356277955) (lf 59930162520101)) (node (node (lf 7822230220957885309060) (lf 14362001413) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 91882494582086001678942224) (lf 8560226109437932765320) (lf 1925227)) (node (node (lf 12684861595) (lf 15302008932) (lf 12684861595) (lf 12684861595)) (lf 31339638497305) (lf 114912858317001) (lf 7584211023)) (node (node (lf 29140078370853) (lf 116561655005256) (lf 29140078370853) (lf 29140078370853)) (lf 106115557138589) (lf 14967070923) (lf 8389492796)))) (node (node (node (node (lf 1597603) (lf 1157563659344281792) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 138552827412566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228341791) (lf 1135026967093543068)) (node (node (lf 139273) (lf 3342663) (lf 139273) (lf 139273)) (lf 4094009381) (lf 125908377182403) (lf 7449894951)) (node (node (lf 31338296188951) (lf 11275395112) (lf 31338296188951) (lf 31338296188951)) (lf 483379) (lf 1053955576194228418) (lf 68727060930667)) (node (node (lf 10805829787) (lf 136349643374616) (lf 10805829787) (lf 10805829787)) (lf 1531963) (lf 46734814781461) (lf 62129722499121))) (node (node (node (lf 1122439) (lf 3260685) (lf 1122439) (lf 1122439)) (lf 31338833174565) (lf 106115691389089) (lf 1004422578034032798)) (node (node (lf 3025491222364862709779) (lf 3244397) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3288719399) (lf 5839052867) (lf 8121032777)) (node (node (lf 7969822190145161576596) (lf 15301927012) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103366442524820) (lf 15906480325) (lf 110016824881924623630434348)) (node (node (lf 10805829789) (lf 109963242962996) (lf 10805829789) (lf 10805829789)) (lf 1548349) (lf 47834259308566) (lf 141303419314385))) (node (node (node (lf 368645) (lf 3195163) (lf 368645) (lf 368645)) (lf 128104984289417) (lf 9445602263833815416992) (lf 1153043564894748832)) (node (node (lf 86321931657363) (lf 11274616837) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 468414498119122952) (lf 136904835899593)) (node (node (lf 120409073901723) (lf 12483436602) (lf 120409073901723) (lf 120409073901723)) (lf 3825639465) (lf 14966972619) (lf 139104127590573)) (node (node (lf 6644097059) (lf 131953878499386) (lf 6644097059) (lf 6644097059)) (lf 95509714830349899919622172) (lf 119311307448473) (lf 17249018089))) (node (node (node (lf 647185) (lf 3211569) (lf 647185) (lf 647185)) (lf 129204227498147) (lf 1613893) (lf 59930162274341)) (node (node (lf 2080579607) (lf 15301640197) (lf 2080579607) (lf 2080579607)) (lf 132503030849709) (lf 1663051) (lf 59930565173291)) (node (node (lf 1319069) (lf 16107315312) (lf 1319069) (lf 1319069)) (lf 66524816023577) (lf 16174948559) (lf 909419)) (node (node (lf 88253503491431971867082756) (lf 128656283091016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100905971885) (lf 1794261) (lf 140754468831420))))) (node (node (node (node (node (lf 548883) (lf 7382745150) (lf 548883) (lf 548883)) (node (lf 125905424130211) (lf 119860995244116) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808193998979228) (lf 16980336853)) (node (node (lf 1302673) (lf 3195197) (lf 1302673) (lf 1302673)) (lf 129205167022243) (lf 46734412161093) (lf 130307766132933)) (node (node (lf 84023517438318590189256710) (lf 16107217008) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132503030833321) (lf 12175328513094859710530) (lf 495454789460115498)) (node (node (lf 2214846491) (lf 92369177608216) (lf 2214846491) (lf 2214846491)) (lf 101716973658265) (lf 8855378520966094717072) (lf 909391))) (node (node (node (lf 303109) (lf 3227907) (lf 303109) (lf 303109)) (node (lf 3154452519) (lf 138553095848026) (lf 3154452519) (lf 3154452519)) (lf 105565935583406) (lf 6376087583)) (node (node (lf 1319057) (lf 3342667) (lf 1319057) (lf 1319057)) (lf 12684992683) (lf 7822338331541218279556) (lf 57181181886502)) (node (node (lf 252219172996677640) (lf 12885426183) (lf 252219172996677640) (lf 252219172996677640)) (lf 1482805) (lf 5436448837) (lf 59930565189677)) (node (node (lf 14966579355) (lf 109962437656616) (lf 14966579355) (lf 14966579355)) (lf 279256166205636634) (lf 5704810516) (lf 132507192107241))) (node (node (node (lf 79790579942186610048679940) (lf 3244303) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3837174991453258285064) (lf 141300197728441) (lf 14967054545)) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (lf 7449468971) (lf 118211393167559) (lf 62129454227497)) (node (node (lf 50031738724379) (lf 16643981319) (lf 50031738724379) (lf 50031738724379)) (lf 4228276263) (lf 7449747535) (lf 139104127639781)) (node (node (lf 10805813401) (lf 128654940913716) (lf 10805813401) (lf 10805813401)) (lf 68723570860085) (lf 119311441764553) (lf 8892402629997261095088))) (node (node (node (lf 9887797121271134814212) (lf 3244321) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8560118009301034123400) (lf 6644342851) (lf 876643)) (node (node (lf 99516339658901) (lf 12483338298) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622121) (lf 119311039013061) (lf 132506789159081)) (node (node (lf 1946378261) (lf 14227767313) (lf 1946378261) (lf 1946378261)) (lf 8120705081) (lf 8781650092566125297862) (lf 9298226494919463764140)) (node (node (lf 93469629776035) (lf 117660629778496) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472891) (lf 136903761928345) (lf 136904835801273)))) (node (node (node (node (lf 1335429) (lf 17249050865) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 136353669906516) (lf 99517413531813) (lf 99517413531813)) (lf 4362592303) (lf 1745101)) (node (node (lf 1433735) (lf 3178821) (lf 1433735) (lf 1433735)) (lf 1417261) (lf 97926090784102505085681668) (lf 129757943210148)) (node (node (lf 963853893275631750) (lf 16912523388) (lf 963853893275631750) (lf 963853893275631750)) (lf 8855234388183685070992) (lf 129206375243971) (lf 130857723322570)) (node (node (lf 2080595991) (lf 109961363914776) (lf 2080595991) (lf 2080595991)) (lf 136902151184553) (lf 5704933395) (lf 131957436268750))) (node (node (node (lf 1351813) (lf 3350935) (lf 1351813) (lf 1351813)) (node (lf 385063) (lf 138553766936676) (lf 385063) (lf 385063)) (lf 1581121) (lf 14967070935)) (node (node (lf 1543675923) (lf 3342673) (lf 1543675923) (lf 1543675923)) (lf 15906250925) (lf 8412670172896167501956) (lf 7584161893)) (node (node (lf 101715631349911) (lf 14227767303) (lf 101715631349911) (lf 101715631349911)) (lf 270246767524986916) (lf 13758980293) (lf 62129722662989)) (node (node (lf 8191210140627843104918) (lf 125355600674856) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559963) (lf 1761367) (lf 141303419363561))) (node (node (node (lf 6198790635083801870468) (lf 3195157) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128104984289447) (lf 141300197695665) (lf 2105561)) (node (node (lf 46732801122323) (lf 1089543) (lf 46732801122323) (lf 46732801122323)) (lf 11879702699) (lf 963883583378350214) (lf 66528037642313)) (node (node (lf 10404368998033204142098) (lf 10200743953) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34088618967078) (lf 6375989319) (lf 139104127639725)) (node (node (lf 1335331) (lf 105565599039546) (lf 1335331) (lf 1335331)) (lf 35738221977629) (lf 16711885015) (lf 811091))) (node (node (node (lf 1417349) (lf 3227941) (lf 1417349) (lf 1417349)) (lf 58827831861283) (lf 5570650179) (lf 7181459491)) (node (node (lf 6641530511650192507012) (lf 13422862408) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62126769446957) (lf 128107132035209) (lf 1080992018976014504)) (node (node (lf 4093878293) (lf 14630469649) (lf 4093878293) (lf 4093878293)) (lf 35737953542185) (lf 62127843418185) (lf 7584211051)) (node (node (lf 55528088969251) (lf 131954281152576) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021037) (lf 51683154083866) (lf 8389492796)))) (node (node (node (node (lf 1597575) (lf 141303956250817) (lf 1597575) (lf 1597575)) (node (lf 6641602578041397330052) (lf 128657222615126) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4362592287) (lf 2072733)) (node (node (lf 1695919) (lf 3342661) (lf 1695919) (lf 1695919)) (lf 3288703013) (lf 125907571876035) (lf 7047241767)) (node (node (lf 18143619768341) (lf 10200743943) (lf 18143619768341) (lf 18143619768341)) (lf 3959857203) (lf 129207314800843) (lf 130857655943338)) (node (node (lf 6375596055) (lf 125354526933016) (lf 6375596055) (lf 6375596055)) (lf 1116998273120764072) (lf 6107586627) (lf 1974385))) (node (node (node (lf 188423) (lf 3178765) (lf 188423) (lf 188423)) (node (lf 95668720124038) (lf 136355548954736) (lf 95668720124038) (lf 95668720124038)) (lf 292766964886405152) (lf 14967038111)) (node (node (lf 1812127763) (lf 3318163) (lf 1812127763) (lf 1812127763)) (lf 8707709976289488486564) (lf 47834058006599) (lf 8121098345)) (node (node (lf 101715631349897) (lf 14630469639) (lf 101715631349897) (lf 101715631349897)) (lf 270246767524872212) (lf 1712333) (lf 68726792429645)) (node (node (lf 10625473221738958618640) (lf 138549740404776) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 855787295844155546) (lf 52232641372183) (lf 132507057856721))) (node (node (node (lf 368657) (lf 3227927) (lf 368657) (lf 368657)) (lf 128105521160357) (lf 9445602264933595545760) (lf 14564335777)) (node (node (lf 46732801187861) (lf 1187973) (lf 46732801187861) (lf 46732801187861)) (lf 11745452199) (lf 44535120437257) (lf 136905372803301)) (node (node (lf 120407060603027) (lf 12080021521) (lf 120407060603027) (lf 120407060603027)) (lf 34088216215574) (lf 14966989007) (lf 139104396091597)) (node (node (lf 6644080675) (lf 119859250413626) (lf 6644080675) (lf 6644080675)) (lf 68723570810925) (lf 16711885013) (lf 2040023))) (node (node (node (lf 918828892453732484) (lf 3260715) (lf 918828892453732484) (lf 918828892453732484)) (lf 102816082665643) (lf 13624713411) (lf 55531981545509)) (node (node (lf 1237015) (lf 14362386518) (lf 1237015) (lf 1237015)) (lf 91882494649641645491191824) (lf 8560262138234951729288) (lf 61030211084363)) (node (node (lf 1286299) (lf 15704342545) (lf 1286299) (lf 1286299)) (lf 66524279119913) (lf 14027448525) (lf 7584210991)) (node (node (lf 55528357437477) (lf 117661166649416) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472885) (lf 14967070875) (lf 17249050861)))) (node (node (node (node (lf 873787397950718084) (lf 3162371) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 125358956118106) (lf 1368103) (lf 1368103)) (lf 516143) (lf 1826911)) (node (node (lf 270353) (lf 3162443) (lf 270353) (lf 270353)) (lf 7315234853) (lf 117111747322053) (lf 6644359207)) (node (node (lf 18143619751945) (lf 12080021511) (lf 18143619751945) (lf 18143619751945)) (lf 417827) (lf 1053962173398221003) (lf 62129722712141)) (node (node (lf 10805829783) (lf 138548666662936) (lf 10805829783) (lf 10805829783)) (lf 34638710399019) (lf 5704925252) (lf 508967238281003088))) (node (node (node (lf 1237127) (lf 3293453) (lf 1237127) (lf 1237127)) (lf 26940786663433) (lf 141300197744825) (lf 1827033)) (node (node (lf 10134659219) (lf 3309933) (lf 10134659219) (lf 10134659219)) (lf 4228259887) (lf 5839118407) (lf 8121032745)) (node (node (lf 7969822186296669536392) (lf 15704342535) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101167217803412) (lf 1941709) (lf 132507057873125)) (node (node (lf 106113677910169) (lf 116560312827956) (lf 106113677910169) (lf 106113677910169)) (lf 35738222026805) (lf 51682885550102) (lf 141303419314353))) (node (node (node (lf 630789) (lf 3244315) (lf 630789) (lf 630789)) (lf 6789194545579406164104) (lf 1597507) (lf 827491)) (node (node (lf 99516071190675) (lf 11275378728) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 468418346611163144) (lf 136904835899561)) (node (node (lf 120409073868947) (lf 12885426193) (lf 120409073868947) (lf 120409073868947)) (lf 3825639449) (lf 16040714443) (lf 9298240007368016167116)) (node (node (lf 3615787041520735256611) (lf 136351925076026) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 95509714816837451367415836) (lf 136903762026649) (lf 16712016089))) (node (node (node (lf 385055) (lf 3244337) (lf 385055) (lf 385055)) (lf 129205167038635) (lf 46734143692867) (lf 486445941139456068)) (node (node (lf 47830836387863) (lf 15301910628) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783081) (lf 58829979623499) (lf 61030076801099)) (node (node (lf 12684861589) (lf 16643981329) (lf 12684861589) (lf 12684861589)) (lf 66524279021593) (lf 14027432137) (lf 7449960527)) (node (node (lf 88255274378863047984037892) (lf 131954818023496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971869) (lf 1794253) (lf 7449862207))))))
set_option maxRecDepth 524288 in
private def p2464817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1df45994b8d8e461fb25c5c0d106612e261df8432970f0dcc18b83bf065d2e1641b806697071c743f64b818b122dfe06a85a096fb1b245b94a5194a220e2538c409076520864108a7096f710241de845896f312ec2dc4b7787a21fc25bac0d506612dce245867e913f231c44f4b7188ee14bc2564b6f90222db430c8ada96db1ff430d8aca9643160c5904b6b8a7214d43464b698c2a2b745b3c7fd15b7185c56d4b658a7e01dc30b876696c714ec2534b618b9e28525a8c53b09591b4e5a886d3134e1b1c4fd46d38da61b144d74b5f814e02ac4b685cf0cb92d465a88a2a96bb2d545adc75d14fd2d6634988fe96af2d543ac8a7e96ab1ff41fc8a7e96a70dd4022812696a327fc36689b2969f1acc35a89a6969b067c0d4845894ff183453f4b4b871a072c0a04b498bc619725a3c3f706792d1630f88049687083400f4b4182fa2b2a59fc7cd167b0b543e14b3b8462099259cc7190d192cde480872311f92cd615880769667104c4014b3191e22cbe57d88f4962b0b5c11b4af188262012001c10100052bb61098aeb8db61a3a443c8c9110d2b563ac83fd0ff91d5e1ff83fd0ead2b4e33386b7148b12ec351400380062b4c484837915e5151e10986db04871cfc347405f8a8a151a02ec5ab0681000e07b8ad31212238407e800300be23a41b688d3004a008c010805d11ba049c1c081b1048624341fb87fd08ba0cf429f8305030201da121c1b115a624241b6805d11ba23a412188030ee6241441588d1877a1fc2458c381160520ae1c08aea8487009c0118409069a106447283e108b2115c172838104851d5e3ab807680bf0db420988f500be2344014802500462bb44218849104220ac45488b51006201409387730f0e187c0d889050c5a15cc55e88f10b8a170c32e84b10b0a2c5226dc8c71161000e47084db11d2000c409890c823b0f8419d405d84522bc2001cad312120db447480fd11c20474001834d08322bc447288dd07c20e0419d8ad50426016e56788fc8007017402d800310062bb43c4877d108621144108825110a21d413987f107b60c741d548cb87020c2c22944db95a603f407b84db121a203c48288b988262b5a26dc90906da23d4014802509b6171447885a3157a1f4c46888cb0826200c402834f0aa618b4165884d917220be042882f1099136e01189090fd610bc47a805f00ba2344014881d08261e5c40188050c3e154c2e184b115da1df44218849104220ac45488bb116a15cc31684db157a23b44788a45159e1cec3f64ad382022b4a596c47509952cae3c3880096531d4c03b4b2789622c9630f85c2823b040408e4b2389461a32590c7530f992b2e3ab8aca963f1dcc58ec65f0d452c6e25d8b198cbe1a9a58bcafb11e12bd6013802515e92c5626d88ec95ab1ac456a4b1385ba0262587c6250f06201a08ec11d11e9151e2a3880095971d6403b411d823a2c3c1b68aca948b1ab435886bf11fa291446e4b118efa1aaa42dc8c710b52c3e0128023024d2c360d6842a961720142a98802961302140a7884510bb232442e4b078ee62002582c77910012c0e185845a8487090c46e4b0187da0ed257dc029004a2bea57fc6670d492bf6252807695f716242d14af987821fc257bc6390a2e17ea56ec75d00ed2b5656a88fc95a71f5c47a411d95a6047420988e9081205140138025069210644728a5d15b92af6014802515792bd618b833295e7009c0128aef862a0cca569cad3023a063c5774af18d7e009c011824695df016c000834f063a053442e8825108a2bb646888cb100a200c2a98ade95d70c2c22e4ae987020cea573c3bf07492b964228adf8f120212569cad3069a2b7a571c38f15c30c2c1334adf8d32200a56ec33311c12b6e1fc807695b3009c012833295a708a408e834b069a2374013802515a62b3c56b88fd120a200c3be89010e7e1a3c199821311c12b4e5678ad315af1dcc4014acf8cbe2b3a56ac21306752b4e48286db11f92b4639688fc959f00a40138682959b12e43514acb8fae2422564c4a309f52b1e3a387fc958b12fc2dc85530d452b0e423889b918a226a560c77d10052afe25f85b8957b162c2d14abb8b1623c255cc3f708b92ade1fb87fc956b218443bc8c310ed2ace18b83c7065d2ac618a835d06652abe2458682955b197c3404aab8e661cd40334aa987e601da553c58b0fa92a96349868f0a7a1d5403b4aa38d261a3c29e84a695430a1c38b4a9f8cc21c6c3824a9d8cc21c8c3814a9b8a660aa403b4a9984521a9254bc10502062a56116822f14a7294c0054a93818e1682548c15307692a3e0f48694951b031c1994a8b884a0ed2544c10106a12a1e245859e950b08a41a74a838a7e1c3a540c823001529a600581fb14d129fe305807694fb1c4438b82b50a6601da53dc2dd03cd29e64228a7780ce29d6412883894e71db43524a71903e002a537c5190e2929b606b8a6b801629a6033881f118e20da533c6c30d01298e531884294cb12c423d4a63918e22a2530c2a90765297e3a7874d00ed29761f083b494b710644014a598e5a295e1e887ee94ab130c289847a94a7021441188c9108929464128a4f908a0212526c4770e1d292e07285ac9493081419f4a4781d616b2522c4a304261a4a521c6b71391290635b8a0c947f0d841b389ba947b28f451686af146d28f635886b71455) (ReplayFast.packedGroup 6 0xc5c1974bdb80d218045ed4c038156029425884bb18352f6e5ed8bf98bfa01a25f4c4bb17bf08a43544bdb930a1fe431f80ab014e25a42c48bdb0cba17942f0895112ca12ec5ef897d0d721dcc35186690cd6167c2d087ed090e1cd45ce4bdf8b122a1c4ba80ab0152022404586d70f9a1f2c39f879497b71fe42d780ab014a2454045864f102a25f45ed896517be30244ba4bdf8dba13ec27c849709a12f6e4be87730ff2162425d86b90b7a1aa41a688028ff325b43fc8bda975707e4558495d8cbe1ad45f447f98ff2261461d897d12ba02ac05480a70fda1fc438c83bd0f921dac401840908262fe255cc6670efa2a624aec985187625f40348089010e206c4b0842b17be17e460247f9987625f40348089010e181c4b48ab9175625842158413171e25e43a08c030ff231041a88803062a0c743b5895912ba1c3c2fc8b00988301a4488809b11a6200c3b587870e1e1c442fc826b076a257418e83ab100a0d3c0c980b70d3a2a542c687d498072eac4b0841318052eae4088bab18052ae605480a706b20d9c1b0896112b2204455c4c039806200a61fcb7b100530ee0348601187530f606a85a6987726143cb808901161e4c3b9806917061fb43f8880314b625e438c83bd0812257438785f907692d7e22984fd8812200a1d1c10d00d7030c1da40698c7e02ac053806900d62d7c1d1861d0cba203c40984fd12f90e8e30883a2986f02ac0528915011613e427d849509a1300e05580a90ed61f243a0877d12f12eae05480a717552f6618a8bb78b222d0e32f87d495bf1abc58f4ac98ee61a8a1d1c63f16be0e8c4ba89850156029c32e89711222026c4698c0912fa206c4b087ed0fe21ce439b83d500ce20dc46384131086200c40285530c4e2b7a1d1cb5f176e01a4035861d130a0e8c31f80ab014e1974054808911ae022c3eb8ac912b22ddc3f687f112c21c641de881b12fa1e4c3b98b83100625e4204870f08a6146c00d847708f216b42e1812d01dd2b264c08bd9130a02ac05288d7122a300c3f687f10e320ef45648965094613cc2d68695098a03945a14ac98c7e2b2461b85ab01d61a544a881e9042625541148c39808a091a61bc5ad0d120d02564c8d7122a2b24346868f0b8612740f48213041a255400f82290212091c022895097b31ab435e8bd897bf104c3f68b8f10061c645ef4c178ed6200a564c91501162b24596868c87472edc60b896d176e26144b88bff07452f665648964976f2d7c31f80ab014e2f645db897c986b16445bc4bd997b230d21d1c6210b220e8a5ecc81309fb22e44b043a389fa17bc402814508120e8c5ec4c3596be30ce31f8c32959302ac0528ac8986702ac053865c97a718845e34bcd8fba1ff2591c6d916452ede407865c96bf25c431f806900d6193c5e9896d16be17142e685d112d218744b289510b162a1c4ba8bcd0b1602240458bb70f2530c623e859e976f1d443fe8b7f12b20fdc1f68961176e25725f8c40d10052f364a8858b0b42167c23e8b7f12b22fc43fd8751179a25f460cc40915ad2fc605580a90f921a345f88694979b031c4a880a9014e2f341a08459183130a62c8862117952f4e6148bd2985f1b643e64c2d877a1ff2615c6610d0130a63108970984f0d343544c2586a22a5c1a74847908e0212611c101184312ec2de4bd392e216442dc84bb12ca178c5e94c1f8db6255260ec76b0f912ee600d815f1771306e27989649833084c1cd4c1791a2261260ac7190d1d304e1e387f098232ffc3e44c0f91a21162605c22906a518fe321863f130a187c6058c0d960e25f2605c0ab015220043f6876b0e321f22604c72d0fd9301e3c9870e980b1fc41de83c117b1300e05380a506b20d841b6895912a2172c600c0eb02852ffe38c87ec8c7f184431f4bfd8eda2fee33386a297f311644b04bf7862a0cba5fac7190ff92fb60638bec97e70e6c19f4bf184261bca5f7c39701d60e6a5f6c47d0b592fae0fc8aac97d307e43414be78ed620025f2c7190cfd2b0e2608ac301092f8606a833297bb197c54c4bdb8fae260237fc1f9065d18fe5ee895917c2258418a863f0c5e25c43218bdb12d2187c05480a70dfe1fec22c8be38812201237fc58b0c3e13f62f687d5100213f437f8bdf8ed62f7a5f0c63f0c5e25c44b4858b0c862f6c30f80ab015217bc2f68801100a051427e876b081210344ae83b50ff61f244be876f17bf1c3c4bc4bdd8c862f6c30f80a9014e2bc4402896108120fdc22c4bdb8c7e01ac034862f0c392f661da895c97af0efc1d34bd18b122de231fc96912da162430f80a7014a18fc5e88bb3018e04ec5e94bd58b122f2a5e9cbcb12a12f464b4861f01ee25b45e7c5890b752f3606380d5067a25625e5c1010b752f262c4859e978f1dbc4004bc58cc21c6c3404bc38916168a5e0c6c9155d2efe18e8bbd8b121f525ddc77d10012ee628e85fa976f02ac054840d10061dac40787c8976b1df43514bb38b1216825d8c101175f0c741a84bad89761a9a5d5c409083211641f3895c97531df43524ba784521a9a5d2c0c70b4d2e8e2c6858f14d52e8624585a6973f031c19f4b9d9222234c04d80cb01a629aa5cdc31d0fa92e66209834e9503198438d86c30cfd208e4648822904b20942428a8094f329e40424b97820216f25cac29d052e10da5c9c10106a52e4618a8350971f)) (q (ReplayFast.packedGroup 6 0x1e8414c82f2997718842c885b899531f3c33f406b889e283c3cb83a30472259c478892f11e61bac3388c6b137e32844c885d11696050c035818101e5329e38c869494c71c743f7444f871e2064531844f141a0c2c22d838f0ca21fa258fc6570f9914e63e285390f95113e4b387d7140a23cc4b4838f1032113c5088773074627d425d88010c5224bc401841f18ba021442188c710f621144648839085e08e44788b1f141231ac4df8c15155632961ec87f0982b1e843f783d705e5298e3eb8a05074627d436f86e51412283425d8b1e912b0c54080835f06a5113e1f387fd08aa115c157853f02fa01da1d1ca63071a26441c089bf062a113c11c842f09a60d641d1810106a224bc4788967083e108444a8c9f1001225631480851092210c46188c710d220c40258123024a03440dc43a3940a3304531838d089e2254506830b0dce32941d14895998208e42698a6306b20e341c089bf089e0c54653889514121b8460a83a38746116260ac2e504a230521d1c9310386200430f83a31951225632f8b1f18c632ec117867f08c22252652c96911e63292662c1c908b1330e32f8a08994f0ef41f38a110fde1cb450486e1194d33062278c9f8ed61df43b98a0b141a0c2c37387c50e321d0466148239046002a44ac42f12ce23c465d8aad0cfe07ec3d0879f05e6149c441848f116e2252647c0c90179113e6478a090dc2298c1ac838f070226fc223844f071a264421782391982204c6518a0f19560c544b388f1125e28446508803057e330c39a8c9f05e6232443e4cc38fda284264fc735193d33063b98a0d0ed624c44b488f30efa282c39f8a918e2209fc3e382850b0215ec03b8a910131323e6478ca2991b32345064cbf85e629d60338a7510f9224e4628892995b0afc15e834e99370a141d94c8588aa326c1344a6394c632b4642489191922242656ccad0dd232f62f087e899771c643968a1119730f9c3fe4cb78dd232d62f387e899671c6c5054c15982a1e82658c0c102e603ca657c1e3043932b65318819190b16bc3ec4b2583ca0eca546c2a50765298e502823912ce23c4497896911e62a3459286710dc231ac3eb89bf141e0c541b08a63194e115422b82e506160c1450687730f421e8c38c8569190a264465087fd142132861b0877319560c544018421083e3282655c22d0cd61a92642c6e10ba601340e28c8509f5329e4b488f3077a0f9c1f283e3065e329c5084a6389a632ac172830b141a1dcc3d087a30a52259c49788011006017c2b88199083e298a655cca310261dcc50888010c3e234422981c3195324c42e689690766170c25884c70d46026433382851415329e03b81e909421fbc38c8690964b25a44798a09164a325c506830b0dce1154652c3bd07ce0f941f18a1100ee16043f787190f99325e3b98c9714220f9c22a82e517ea1e82592ca8d140a2c9464e8ca390362832531ca6301093276504865f0ee6318c10f8ca305ca32743d04ca3941209840f48681193b1cb464cc81314212c9650486e7141a1dcc58f84b10b9a2c92645c28707652c96592880098df187c4004a8d940a08e4498896711e224bc4b488f301ee322c33886e118d626fc18a87d7141e2a341b0835106a6108420f821f045a31bc4c88c99142232741728ca106162832650c7730f421e8c39a805f010a21144648c9f907221b455581ff01a20cca64ec45504c2326e1de8c9383d20cba637c6e10216174c026810904ce099417f82070132007c2638c6e951b1b8463589bf062a03dc546899106be0d4c10f8c93126201ac08681a307692a3663589bf0dc2174c02687d7141e0d8418a8353043e099c132845103d22a340a14c95892e1a32649c3bd0892324a645c931141232546458c991422326c506830b0dce11541de87ef0e3216143e64c9b8ee6325a64cc3e708ae01ac0cf810c992f1cb43d087ef05ca0ef422a4c9594123224507865f1262322c4c8836d191e283464886e7061631cc229876b077a0f843528803137e087c1a38c93865e07a41304c91833e112c1d14c8f902632366048a109917282432f8a05126223cc2e9804d0212322c506830b0dce09a413381e903c2007c26284f708fa1a0a645ca05021201340858a0912d223cc6468a1107ce0ecc1da8c8b0e36282c0bb827f14fe058a645c773191532363b9872d1917197c34087a10d4a07a4172821f04bd32263eb8a04990f16140e48c70990b128403b4c83838605740d74c81897631da63fca4513e931f60b883b498ef31dc3514c7b8a2a11ea63cc591140d31de3e785bc98eb206c2c287ca98e725a4479845b08a620441de83e507c628443f780770e3216043e34c718ec21f32637c49709ed31b64df8c6b84260472634c1550769319e250868c82eb0eec1d9817514f931961ac8361137e0f842294b298e321c423b0c75516511d7e3af80750ec1318e32f87730d4910a618e8419074d109e2148093084d318625d85be98bf04042df4c5d8842316e315880498b3186c30c807698af185430b8076880301cc03a840098ab1ac43534c53867e0cec0bf80f098a3199c3ea4c4f93b60f044f64aa39546313601886929897197c5b94c49863a102c1a74c47840e1a3a589c0411625311601680310b59310e2c58a869883231c421451d88ee14723abc8ff0eae271261dc60100d1306e3b58a98980b) (q (ReplayFast.packedGroup 6 0x44601f8110821f00fc0874235808208d2089c03f0225129e01884a681eb00b407a431181520c42119c041046508de0208236895b00c425644a9806212a2257c031095d0876017821c843300bc10c421b805e086a10bc02f042d31a60168cb08a3b14bc28e4b7180622dc240fc65f0cd219ac00581ff103e231c4354a9185460c42035c06b193e283c6438381137e0e344c8843f06b231a449889690846109404c8541081215f45488802993b204464e4c8798d232f46434cc1809a050265ec81b18d1328e3b78802994315d42794c9f80d624c44b4842311e60e3c634830b102e1b943f485e50bc20144133826903c208da64ec3e716821172548c3150616259c478892f0ed62a4464f87cb0f9227d436d87191412197c33f8805069e0d44240819701f22a52643c93112d201ac2118425013215f41858409190e200c4b488f30ed61df43e488431415321e1f281c908b932163a087fc98e7071422e4c718aca155c3e54c6d8f8a15643e64c6980d6102456b8a0c96d7145c2b3444786be2a22035c44713ea01ac356896911e61ae435e86b3141a283c504830b071e205c22a83e507c601dc3b08b6b0f991ea620f8802889301340a1444780d61ab44b488f3088e11241f283e300ee1ea45078a410d620c2c2c08c7114111ea61c786ad19791126223806b0d5a25a44798449141e2904358830b1412321c22c4449871e327422a4447888e01ac356896911e620645078a410d621ea45048c6d18d20ef41f083e507c626fc03b831509421122634c06b1032283c3588a09088e29043d486ad126225a4479868d0d1e31a4250821100ed111e642844713ea01ac356896911e61ae435e86b3141a283c504830b0f8a0e3c3b083e508a9111e223830b18e5111e22383e312d223cc1f28077190a01ac356853918e732146394447990a111c64ec30b18e701ac3568a41141e0e3c65e4447990a111c0358455071e283c22c86ad14821ac43e28a090e7e282c3338c7298d31a343478497040e31a400f4c6d86b20d846364c998c42281a642c819141e01ac40d8a4098e725a447987190ec205c4632c3b70f3309ac3824447888e0c2c225c7731419111e03584470ed61ab422583e512d223cc1f180770a7228343cc8c848897111c3b5806b0d5a25a4479845508b20e3c507844b13ea1b3c3648a0d14121f140be8760889701ac2238455071e283c3b5844a95231dac3568a410efa1ac43e28a0b0e7e2822225c6ad18ea2902223c76b00d61ab44b488f30ee628341858817141e2a441de83e107ca111c22583e3137e319403b831518e627d43648a090ec21f1c29a844898e71dac6394a9180d61dcc5068817141e1af44fa8a91192f1df45054c9384ee0b8a548c773141a2044508830b0ed601ac356893112d223cc5ff8a909923125c23d4c85877a0f9c3f78a1097eb1d24387852f0d1911460bb83b4889f069c1da43a38b222812035c06b12d223cc2288a0d0616321446883a313ea113c1ac838d13220e044df8451141a0c2c5fa8803084201ac498896911e611640d881c90386324c5ff8c9099270c54498896711e224bc4b48c931416199c62886a50d4611ac1a684b9152a03240904c938f1a1e2c04c4c918f921f142c1857d04ae01dc04c8277056d2fd62288a0d061601ac4b488f317ea321650883e708b22d065a087fc97eb1dac2288a0d061601ac4b488f317ea0ef41f283e30fde01dc38c85830f912fd63b58451141a0c2c035896911e611640e4877d1416210c3e483b30b0609fc03b48438e861d1403b4451874627d4227838d13220e044df835900d610bc11c896711e224bc4b488f30ee6114450883e71086282c30b8b149087259c4978bc7100606645fa83150f421e7c656856d010a210c463887b05e60a6414b832e962b297c3fe483784fe0eca228c31508a1113e035844f141e0e8c498896911e620dc506830b08aa116c1de83e107ce0f941f181cb137e284403b8051062a0d842c187ef065e321438c81e90db61f2412f8a090ed6087c33a86a4906f0e8c4fa896711e224bc4b488f3192226fc3b98c9305ca0c143d187a10ada2c54401841f084220da649c06b08aa0ef41f387f1142132460358c6b192e2822620cc41010920de6528836982b14343874bfb85520a2a58acc5714212aae29d869494eb12ec5fd406b80d6328a528c6a1069d211614f832e90730b34165834e906f2944555406b874627d4035838d13220e044df831506b210bc11c896711e224bc4098a110ee61146401841f084229d439a80d1155620dc41c88c71192210c43e808505e615b43d140d181a20f64198406b885e08e44b388f1125e01ac50287731026284462e88031002107c3148085108a210c46488c7107221ec660872d155628246358ca5137d1126649869080d73264035844f141e08e44b388f1125e23cc3b98b1505ca114422483b50f421c643968a0918d61a3c4df8cb104a632844c885d102852c56468806b074624c44b488f308a60ecc0e5805104d2099c64e8207162901ae64c844f0fb21e5c22783a313ea10bc11c893112ce23c44b486eb0ee631ac4df88031002107c30f8a750e321c7450587f1077a3054172845104ba01aa60ac453076619640e581c3050a324404c85c30ac6156c3874a758fde1e7c60a83d907ae15bc53a483f80ce22dc41f4cc18fde) (ReplayFast.packedGroup 6 0x368600a89149b3f00940118003024536761e18a768e031c041394d9b8fae24ca55fc629157d36662a885b89b2f18a45954d958e721cdc5354d938ee627226c8c9c70ede27225adcb5b0ff903366208a4f1b1216842cf848d090a2e1406688229b1f36242cf4d8d90da293a412cd8b0faa1a0c19188249b17199433188229b1316342c788229b0f11f434944839882211c41384831709361604e80a10495360e24586cd0b3e1f3c5574d8185820b2c1224d7f9882211c5c28483104e35f62c780cf0b41120e2c684830b3d34061a888391a02041a6bdc69511fd35e63eb8a16956b053c55a82729aef1f5c50c4d758ee627ba6b9c8ff0e8e1d44481876f120d35c63eb88f69adf1f5c50a4d6d8fae26aa6b5c27d0e2135a618b83c51acf035c1984d65802e004c0204d63808a09226b0c7050a4a1c1a6afc74b0d29357602284e09ab707e46024d5983f21a126abc77314712c261638b089aab346c4f24b678c1618345b34d538ed631ba6a8c6691a9f19ac5294d4d8f0a200a6a5c76f14b535261bb83c3862e0f0a6a3c3330b3b1f3c2ce86829a8b1dcc52d4d438b162dfa6a0c58d0b1e208269fcd1b137534f669887d51a7716644134d398e7a019c4604d379a3626925f6c1f917d934d636a89fa97db1a0c5f683329a671df452d4d318cda165c3ea4d2f862e199c3ea85990b2e34b43528781108e209c13781ed03bd34b6113822314a534ae0f48b869a531a4c34682b3042d349e178843087870f0c692c1f5065d348e283889f170934862c48c509a3f031c2d64d1d863a314268dc40d1009346620c8a849a2f0bc41b784309a2b0e443f44d1386ba2a12688c85110bd343e20c83509a1b1b5c3474d0b8efa285a684c41d083629e2683c5910fa9341648589810c3228ca30dc6610fa9186630d861916cf297c5b3488f92e2005c00980151149002e248800b112d11b623685a10b3e033c26a8527111d340e18b87d4911f1244447866b1041340642b884699ff12342cf4cfd8d962f7267dc317168533e65a18a1499ef16245a14cf599ea0dec1b989a099eb26941bb89ba99e70dac1b089a099e30efc4a04cef863a0d3a389c2790e25155e2ab856109f133b6143817499d703b41fa833c99d30db41b5898699cf069c0b14ce586fe01141254ce38ec201dc252869499c30a1c421871099bf210c3874cdd812e157438b893905112ea63338ba899b3334c66c4cdb8cbe1c8c33f4cd995e2273a66bc913118a3356330867e9997332c5188723145531360178c4c99a710644024cd1805e00b419f4ccf8f5e1ed438746d18d8e1b445164053814a014a666c36306ca261a665c71d0e5a28a2664c101132925360c085ac8c7f18fc302894c998f0c3c15782a30e2132be23b849916d1252600c89488b6b197c11487d50d4e16d41a94b698e1e24e43b44a918e221a5449ac1e3126925362fa8609127201da4a4c0e5128b0cfc19e82b10431250618b836f0dfd24f628c847a92731c3c1548716926b0a9410b4931863a102c1b18a84925b07dc556492590262da200fc907003d248647b8924923b23cc490491991d62472487c90f1231245648589149227240c48948cd91de2332464c8e31191231e46d88c6918b23fc46248c391be230a45bc8e7116d229647d88a49143235c450488d91aa223201ec02b007900ce4678032910300844404929805e32ba04cc2cf1521014e0158052809f00ac027405180560142024c09d0091011e04e8046809702740254049806a0122023c035008d012e01a804a802f005c04c4015802a0262009c0130131007e4a2801e924b24d400f49219262007a48ec929003d24664a6801e922b252400f49139282007a466c92d003d2326490801e918f246400f48c5927a007a461c91d003d22de492801e914b24e400f48a1922a007a446c913003d023e047801e811b023400f40438086007a020c041003d00f601e801e806700cc00f4881919a007a048c091003d00fe01f801e80cf2234033400b911a002a042c8b7010921d645b88a4907b230c41e482d918620b2414c8c3105121ce4618880904f2314413486f918a21ba42bc8c510ad21464628850906b231441a486d91922282427c8c910e9212e464886c909323244274841918e21ca042c84b010920f6424808480cf2104033483b9076019a416c83d00cd002e416800a905320a40054827904e002a65ec53f00ed32e63308aa698971acc6254a97806e2a5a54ac03915292d060538b4096af20445ab481f804e207a62ac65f18a91d5e3a8875695a71db45694b118cce2c4265bc393196d318e3578c6297d71ad45f54cb186c22bca083c037020d0bde05082f685eb028417a42f981420be20dcc09f037106de04f81b681b7009406d42f381420bca100c027040107f601381fc83ff009c0ff44c180761302248c0290921123e014848e8ae3028c2b8404980460122023c023008d15ce05185728097008c02540d9804a0362657c2a5195d327e4068cb8990f0e1408e4a9181522a42635c38118d52cb60218b2c96c700c45b14b5180622d42268c04309a1133602184cc899f010c26744cb8086132a255c0310955014e01e80528b0f02ac2c340ef805a03ba078c02d01e103ce01680f2861f02a4187430d81520c32189c0a90625073605381cc809f00f40274051807a0142086c03f0219)))) (q (q (ReplayFast.packedGroup 6 0xf341974e83883e3a0641c88029cff2354010876b1006200420f8e370d622c7273ec2850e2134f669e85049cf739e43f646778cee168a73cc7d50ce6167a739c02b005e39ca73bc6cb03f21a0273ac1a9027139ce18582689ce3350443581fc9cdf198c33288209cdb1dcc3d04e6b89762ff23cec79d049539a62c48a869ccf08a44614e658d4e03fc6964e63891a12145354d7b8e321cb46bd4cbd867a0cec3fe80e7056632f2730c73907a61fd2615c1fb1855397e3a5874900ed3976114866906a6040c4134e5b81d60cf272cc07300e21d9a72bc3bd0681395625d8e538d821a9a728c6e309f5393e25e84bf14a50ff61fe83ff00ed2cd63fe868f03062cd2726c58509f1392e23a84d09c931dac3e24e4782ee0ee2722c3b507760a9c20342c3876a0a9c1dd41d9858607641384e43876a0ee416c8bfa9c83084c3474d238fa20cba238c7d50bde17cc23886fb0c4a14946914a6983e629a271fc3d71c7b1ce43f74e3b8cca0c643ea4e37807638da71cc7d712fd38de53b8e2c9c6b1f541a8834f0cd203e4719c0fd152938c61e383309c5f0e0c08e410d83460432716c54f1c5706645274e1f86a20b241a94e1b81920c6c1984afd8b5a060c57e4aa999d62aa2539c66714e5382600a8017007d381e2f185d51321376e0e581429b9318945954d5b86ee356a6e1c58b18a136f6051809d09c2258a6cec625100135e63108a149adb07e41994d3786121162699c58b0bdd34be18487c885230e94139c1d3052209ca5c5c6c3135d075e0eb81fe858f304c16349718ee638922b7c0d502450b1e163856f136e25c430089ad0c4235b24b8c9711a6d0dc61b88b7492e30c5c6b6880b11be255441289b118a216242c88dc9135123ee2c489a88adf0b1c669856f11f628e46ce89f291f723ec300835d12e21f5c6ed89e692e318846ce89e891f7180451186211aed15be2b78e068da7138c23a84a88adf0c5c6998d790bca175c2e785e11a5e1b4c2b78b61132628140fc8e1e8adf34bc6bc85e10bca206431586290c4225c41ae88fb062e2b643b78add1b7a24ec4b9899713f6293c2b78b8a9a5f35e42e788191a5e370c6a58a169b8718844b88dc28d8f1b1c6de4d799032382452d876f103230cc6bc8d7110492136426862c9c1330cc3108a5b0ede23ee47d8601144123ee47d88249b87352c7114d339032241c4be88251a6628c26dec1f9178934be40c8bdb1c2d313640c85e118661b74626861712490b1e18b82c7136e254c48d89b5136634bc4d2840d077e201456e880316161dac3b789b11b8626bc3a38dbc9b870efc18b8b87074a0e9c0f981fb0326370a697c2c7136e204c4d988df12aa0c5c30b8601135a34bc4d78e091352162c70d861b136138a645485709c13204c46f89550c32352c4d84d2f8c2e237c4aa8924904b185c70d42c7858e20947048d451a5d389e38d879e9c4b028c05087a295bb106c700475b8eb62b726c2cd8503f225ca4b8c60112e1388e70b8a2112062d72710c48709b1385e70b87471c1700bc01886949b9718444794d2f946e28e44ff8cd31a5e28ac0fc86111b062832697c9ff0daa241c4be897b120a250c70b8b5d146234bc5114825904a382c6e58a391bb627ca6e5cdcb1c2120966a288249c3f0dd45f04e1d8cce28a270dcb1507f2315a47dc60111f534be31286271a5d386601d80370b7901264188048904b28dc51c8377120a250c21784d3062e35243088a0d1c3228ac0fc86cb066603542ce80cf104a20cc43e80490496091c15e82f69c33185c483897d1249385e56383fb1249385638d867e9c27070c22c4e099c120b1e7088d45058d22d641e8a4f116a18b42c58a770787121c2cf42c79c160c5c51b8943120a25ec4f7840d077e0f0c5c38331074e0e94585880303da064c0588167058e021441e8a4f104621e443082731a62053a708cb071c21376e2068dda9c23346c4f74e0f80be153c26f4e0d8a563572705c37706de27c26e5c41910061dcc6e54ddb877e349a6e5c317146e250c4bd89ef06ee10341df8ddb06620e9c1d28b0b100610cc0b58193058e372a6edc9ef077e0c5c6ed8611141938264098e079a8a28e2702c0d50b45380e35187cf0b7138063bd88029bff37dc6fecdf9170a37ee39987ec9bf30f2c3f84df7879237d639a87ee9be70a7c3f74df18492091c14b82f69bdf1cac3f74ded815e16826f5c66b04461a926f4c4bb09b1379e41a883a9bcb2aac6f2466f8cde1f526f2c6950d1e1ebc36c8a4d094d37662c5859e896712cc6ec4a8f951e0cca6f1c0af020d378616482bf0491377e2cb86690fa9372e6e581b69bbb1a3c34a86dd094d376e1ba8b749bb3164c2dc42ed85da1cd43d04dd78b1216e26eacb07147136762068d1697170dd45c58d9c9a2f0efc68b4dd38e7e1a326e8c6951b9f24d438a471f94661984516456f8ade1c7c3cf4dcd808a13726e5c83d10d1372630389ac9b8f08a41244b09862e0cc41d383a5019e064c5844dc58cd61f526e1ca4f109e09ca6e0c1ed066536fe3a3869497170c5c1e28b8a9b7b0e946ddc26b0e2136e620e841b149d36de39c892c9a1f0c746874db5845233ba6d9c9a119e636c618e8d189b5f121c2704dad92b2004c00b8015119136ae2b187929b53128c2d6418f831e02dc0a74da78cbe1ad43414da590ba053a6d1c0151185) (q (ReplayFast.packedGroup 6 0x1af4477406f86620cbc06788d5119e00845c4882303da07c4023806e971311fc5e44b5994ee121c5e44ac58c5212dc2dc406f94ee3a446d7406d864e00c423288db0b5e32141cb8011001e003448a8239110a23cc2c485af08ca236c18a803111d60d6c46a88cf005a00ac010800d00de01b409d80f70226323c70f83530b7a06141de8331065e033c0e88e4e80db00c44758011001e00340d8881f00da22da40fc35b08162e22036c1b1006223ac1ad806d077a104c219406d88ca236c0e0806d001a2b14018806d001a10ac16c881f07712b161da881f8c02058a037c03111d60d6c44288f30b12119446d8315064e2354467806f00da00b40158011001e0084006890f080e0f44198832f01ae033c647813b036210cc21b8b95081e10445ac881f158a293c6208a7710f60bd439987f4991f16bc18a803111d60d6c008800f001a03dc08981a306a206a420583b5116d3216016802b001a04fc0a18bab833e044a485c8d5119e240e4028b0b10991196008800f001a221447980d51d2e00340078011006223ac1ad8315110a23cc2328601121d221601888eb001a0044007861116ee243a26bc031082623aa232c3d116e902d616d83ba80630044007800d005e35c405a890b190e2324018890f1b96240c4638b811d5d00c6007800d002202d44858465123a00c401685d70b591196007800d002200bc6b880b51216321c464846511fe135c463835f01aa22144778bab0dbe230c0228eb102452eae442859b002200bc551488b84522252442c031005e1b7434944d7816a240c4854465801e0034008802f1ae202d44858c871192119446d8391110a23bc44588df09ae1fda481c5e51d59222e245831511aa233c010835d03f21b345578d6d1ab2199433180d7019e3652442c3910022003c00685e70f061fde604801e8f07205c37187e888cb003c0068011005e35c405a890b190e2324604890708ca237c1c784d78dca39ca232c0d5175502d66b8802d005e02d447183e1068102d66b88011001e00346ed88c3016a23fc23284d7121d1cbe3c18c4089af00c40178ca688cb0c54008800f001a230c05a846511fe135c38c8e0a89af23fc1f384d70fee382a26bc8ff158e1ff44818d730e0a200c1358a7088cb23fc018802f0f9e1a543a38e88816b0e74008800f001a02d448783e708ca22a4442800d001e004448781f90d960d8418a842f06660cbc0b783dd00ca0a64150824b1ab230ac4898011001e00344098c85003e1e9402f84d70ae11196006800f0022243c0fc8361062a233c0108333065e119473b86650cc620840678dca88cb05bc006800f0022243c21788d500421c6415083dd111620fc397890710221ff205ac1f90d960d8418a839d085e23540108e3f06660cbc1ec8e7914ee2e1441d887d10b6224c75d80b501aa03240a68c8f0f9e39dc341872d08ca123c6728cad05ed3aee21083511d73065c4024e798e6e1fb205ac36103f20c54365832f07b20ccc1ce885b016a11c6058814c816b0d8471f8021062a0cbc1ec88d50fda1cdc41d8851066602d42ce8e78816b2354008800f0042003448e80db016a11c4759c5fd1149323e18a88cf00421f5471d8663104203e46474e8b87ae37d273fc42101fa0d426edcddb1ae20e740158011001e00340178e8b0616206c73f88cd0dce098c63a82df046d3a2e0188011001e0034017801f181223fc653cca70fd939fe018802f1cfe23fc36d86929cff0d8418a88d500421b243f887ed1c7e0f6438c87370e462e1453b8e7f0f9215a432f87d51d660ccc0f9867d09b223544678021097212d441080b906a2387c7454eb38cbe210418a88cf004202d419686830902208411681df069e0b1413a4e9f806200bc36d86909bb70044007800d121e376c74f88c69d4f0f7441688889d3f0044007800d0c0222943088d4311e5376e1c68d7107ce00b4015800d1026072c6ed84570272174421281129ae3239c7538d711d66236c008800f001a245448781cb001e00340088e9f11920d8420c831d005a00ac1a880f70276174447b8011001e00346698eb78c4218044524eb38022003c006890f1d66184448e4eb3801a003c008890f122a0db474f88c908320c74018802f01aa0d3c75b8eb311fe1d4434886db1ccd3ade008800f001a106475acad7003d3ace199821f005600bc0fc88df0616098c3738ba111dd35c6006800f00223a9c4878e9f11923ad46b8835f1d6624846a1891d0b9231126b8ceb511ce0c7446d8d711d5a164475b4eb5801a003c0088ea7121e3a7c46488e7063a229430388f31d6a0d7c46d8d711d723ab275ac00d001e0044753890f114a181c47988e7063a3ad46b88eb98b123ade018802f0fbe1a4c5a188fe9d6b003c00680111d5a231c7578eb391ce2ec620c8bb09d630404757c7d712413ab61c88ddb805a00ac6ed4eab8bca376a753c8e70022003c0068ea71d53304c4644ea7805a00bc468834088730cfc21c83409d4b118c2824ea3820a16ea750c82d11120f6a5acc031005e1ab43588b589c6303547184e9f805a00bc1fb83409d3b0f841d94e9b85aa0c3a74cc011001e00343008e97914a3a562c585a09d2710d40b684309d23149c5e44e8f9d1a10cc0b58bb29d1b05bc5d94e8b8842293a582c62916093a2662889029d0f0f1c3f74d7b806200bc6bd4e8583f6) (ReplayFast.packedGroup 6 0x5dc1db4d678a7a12a269ec621100132f6297851a97e70ab418848a1854a0a223a7c813001a2fcc1fb808f0e9e22841c0830f055e1ff2450c74f07ee0034450833b067a0aac0c08c59197a03c23a7c00d07ee1d3c4508d3d162a2fcc3fe875b0a7e1d8c6aec2b306751d3e1fb874e9a7b0fdc0be845d0e9f0e1448a874f0ff92fce1fb881117e61d643fe4bf3801a34f41c088a110220fdc3fe8acb0ea22fca6acc17702c534f640883f71a7a0c2c18487fd0ea2086419d4d3d801a20441fb8b4108b9335e1b08bf694e31514715474f801a1fec3a789130e322284019888d1102185c3ad8acb118a007c33086c30ede1e7c66b8681153e1c0c5e3880314e2017c29381d3058a118c0cc88b7105e211c1d088a71a791d3e00688a10e9e315a668c181190b0cf41a08389043131160c0833c97e708640c08340904b00344124a71801a023c5fd8a6b94e2200a534c48d090a29a2483c7ed0fe2200c0b782a10b3e14ac41f88bf0e7639ec3e883470d4923de284847283ef197c0fb88f711fe241a485c5bd0a9e16ea47bcaad125a23da483cd2d149e091414d8a7691ff089c6c086a4904b204c41241f783ee23de0f78a6a91e707cc18c83328d9b035436648eb8bc21e0a471c6e50fd1233e0228d5d047e1372366c6cd119d237e1e681fb066d236e35a84bb0916373208dc0450235235e1ea87f091ab189c402459d8b221672467c1f91ada1f4455747f585ca1f1a3f1c4810cc61a0a3abc48b1bd1167631085ba89af017c2b941b59062011a08dc4b509b901b63e98b7e8063105c53c402f8c422012016c5890b7900ae2b2870e8043062c0c6880480230c6c3ea400f85920af4218400d91ae00b4008800f001a00bc03688e30fea241c01088ff06820ef401588df1d3e1c643ab87ef121d00ae03688e3005a00bc1a083bd04523212010c011001e00343fa890709ae311403688e3006223ac015802f1ace10c4172811b119a35c447b80210dce06d4134821f070e3342010c03111d6311426b8011001e00344858d670866046c4668d7111ee3564218859d0536230c3f182e711e62fcc01085e311b500862c484d7188a00c447588d5119e008408081b317960d542de854f0442120a6b8c5cd1215356626b8011001e00344858c4506420d4407c810311b6174c4904bf38022003c006890b188a135c01888eb1d1e173449048e78642163c3ea459d80220034007811b119a311401888eb09ae359c21882e50fea241c2ce821f036a399a3f1c7e3121601b44718031005a00bc2ee8bf2836b00ac01786e704c5046e008800f001a1f8c48a86c90236239c0da84890cbe19fa473c011001e00343f189151ace046c3648c45006223ac26b8431052e2ab22cec011001e003462284d700da238c67788b70fde35c211fc5430ae5046e622803111d6135c008800f001a1f8c48a8d6708620a6c364843300da238c016802f190a06d424485290e6e1384487823f1ab2237c19f88e7070e0c74463811b06a106d6008800f001a359c642803111d6311426b8433086216740da891c990b0044007800d188a135c03688e319de32126b8cd59121d06d646a8021036a29dc43e802d005e01b4471833f0fea1f8c4858031057a0bd411c85d9073506d6485803111d606d42ec88da8b3b0044007800d0fc62454364803111d6311426b8d670866235446780210916169c2cf816b0fa6163c2c6859d10760d3c0e888269acf01b4471802d005e395a3fac011001e00343fa890b188a0044007800d006223ac03688e31ab2239c18e84d706a200b4017833f06820ef421882f111be0e1c4638101124217144798433022e3a623f1c90b00da238c016802f0fc60cfa485c06d11c600b40178341077a0034007801112160c74642c8b71ab232123fac7f5121d3566016802f1a4b0fb41a04cd1918e32b60808354991f12142cf47f580da238c016802f06820ef43fa490b8022003c006890b006223ac20588b700da238c016802f06820ef41f68c858fe2243a3facd7b0fe9242e4858c4580da238c1ac8cd092170d4407b806d11c600c4475802d00560044007800d005e0d041de8433086206c40c48cad0276231c0808117188a23cc74a890a972b0f346924b89879a0cbc477c2970861221618a8c0a9067172c2d644b7907621bc0ff44658a9e1a8a036c03111d600340078011096e243c1e8846511b601b449085d1062a0d6c016802b08260d4407b813b036210ca25bc4b70c3e00c457888ea896f00c44758413001a004400784b7101e3ad225bc03111d6104c23288db001a0044007806d1242174418a835b005a00ac5c78351122603dc09d85c3036212c421983bd0ffa2b1c3a088ff15be007a112c2e1085501b6036803111d6104c008800f001a119446d85af0bca32141c988c303e30c541ad8a8480df08941a7406d862a00c4475835b00de01b42078e8080df0c541ad8411020a0d42036c031110a23cc008800f001a245423288db00da178c5c488ef0b120c9c46a88cf005a00ac0378833149e12dc2dc85bd0a8a03dc26f804704720e5c328813880df00c4475835b062a22144798011001e003448a846511b601b42f18b8916b223bc2c488d5119e00840378831106a310425b85b90b7a151408184d9090e11fc41d8823079a07c41974b59879e359a037c8d5004201bc1e68b589713))) (q (ReplayFast.packedGroup 6 0x24b266ec56519b9339636a8ce4976b199c5da4db78d6a36da59cc661167129c60518a709c5b00ec71644d78ab6135a450c1e311410436061810c9de301a400a8013002e2462589c0691625359600a8d649ddf007410b4eed8d2611f42d34eeb83d22f82036c06d17c13ba620c8cee920f1fb438c890717913b9e00c820d18a52fde1ad8bf683e3104c0f84ee5926a0eca771c6b91cd53b863e785a09dbf03541af83309dbb03ac76dc387067d3b661098ae89c7b205c68a4caf83c60862654caaf091630ee0f48c338b4e031c1a14bf9850e1c425edc01901e52ebe2058bae978b0e1c2ee80eb08912e763588aac96f732a42cf4b05862a0d4a4c2c0fd024926063618bc492fb1e2440182c911a525b61e48e3c92d30e0c72d4965862a111a077c01b01dd25867288e4b09f1244614d82a1086d0a6614c82f491a7197c35247f98cbe1ad454c44d788f2132a055c61f19a502a62ec8c00814f164404dc62116f1021e24e8cae80d301a45fc896880d301a42c487f880d301a404385d112da135c4b08c3b130a2604314862b013625f440d80ab0152029c3f687f10e320ef43e48d9908b1026e03485d112da259461d89851222026c46987ed0fe20a847468b8512ea31024c0cc3b130a01a404385d112da2594488809b11a626044be8b050fda1fc440088050b760a84746877b032a29e24c0c4d712c230ec4c2881b0152029c3f88b7b1009259661d89850fda30ec4c284d712c201a4399852b12fa206c61985d1179225b226bcc3b130a01a404385d10bc625b44b2858911ae0f0c03480870ba225b42c48b9d09ae244404d8abf0f3a310226bc069010e178c4b285d112da2f6c4c08b9d1876261408a809b11a620c443188a9170a06dc1e98ed706f6011c35e84bb0fde137c39a84d69daf0f4c3f7829b086d021e5ed8981010e1fe25cec417173a2012765c143028202fc0794b9d8c561fe2554c36706a90ba61748aa892a31cd417787a08bd31a3434a82570de501a65ed8c3b130a01a43fc858912a2167c08085bd08c216840698c330b5e166c04d88d30bd2134c3f887ed0a560a840338b9d112e0c7c6face7b092136662048c1695930d9418a8eca92eb1dec3d4495987a637d24aac7350fde066e14c87a082a3154c6cc4119841a0d02034c0690ff216244a88c3b130a026c469811912fa206c4b085a10196034c2cf87f10fda2be429582a1105a29dc43081510336244404d8d97149e1e7620a84678f12200a0cdc0ff0c56008420b819a82331fe42c489511876261404d88d30b42167c5c087f10fda034c23e852b12b20a8438c872d00ce25d444b86950d1a07a410986ad12aa119c25d80450b7a137c08c879c88cf1ab4248846708c22b2276ac621160d01a62f580689da71cfc4834ed183d2091a767c3c10fdd3b361e984308a8b15142a9879e9d97104c5444ec98cbe2df2763c04b024d3b163b78b329caf103456b4e0389762b7a6e0c33f017e314a61bc29b0861307e0af83b8981b1c8c3404c0384ea077a59cc6c51cad25e618c8dc0920f11f434645bf8286050405f8112814b2ce43f6408b86fe02260228122810f16bc05580a50112021c48385bf12ca022c4b485890b7212c427c86d9181916fe48880ab0152026c46984bb16f216fc70187cf0b2a164c3b587730efa1e1c40286a712fa25e40ca873f1a5a307c3e34907920e25d2045c5af186e1b64251897d18061dcc70140878b5e021c044c0ab014a022c35686bd1d862592043c0870112022c310888f0bfa25a42c48601130a18a431589110136234c2cf847d180616843f687f102de14ac1508a77149e1e2435482c910053b0634187d10665241e61d898518121ac42d780ab014a026c469808b00d21fb42fe87190e4625a44bc85890b42167c483847d09161dac4b28ec109e53b0e27c8e4b09f53b0626884790e1d3afe3a4849b0e1e158c23d4ebd86161f1275ac3ed07653ac655c89da9d5f06045b18ead803603c274fc2870e2929ee19f833b02fe29ea74cc33b1d2f0fa41f580769d130cfc19d868f0d2605fc29e8a7b856a01da384c709056629ec0ba4e81850a0ecc17087109ce70afc7004e67876a0eec0c182a700ed399670185b90b7e1e1c3e785930b2a399272fc3890716013a72bc71b16e538ae29f818300ed34ee2cb8d3a82e305c40b1432386461f52705c61718ae2b2c1f787fc9c13204418587cc9bb7200c58580210582293a342c029004e1a126e6c8e7063e209a6e5c06711821cea6d7c0e501da058a463c951002a005c00988c69b2b0c545a14d81862a0d6c1a74d7b89d62d8a554c2ef14f100360068aa887fb00341fe4d73801a38223adc00d0eb535c60068e5e962b003458a4619801a186259ac00d16692bf60068afc96b700345ad4b67801a2d9a5aac00d16a935960068d6499c700346714ce1801a3382676c00d19d9023e006808e99bf003466f463f801a18fa046c00d011900fe006803e812300340484041801a0102021c00d00852d060068b40993b003464e4c59801a31623b0c00d0ec1315e0068c5682eb00340ba4843801a210a629c00d18a52db60068b6c96cb00345b24acb801a2b2a5b7c00d16dd2d760068b5c924b00344924adb801a2b6a5abc00d16ad29fe0068a7e9537003454d4aa5801a2a9203bc00d00ed29f60068a7c94bf003452f4d6d8306) (q (ReplayFast.packedGroup 6 0x262a5ebc31717ad2bd657a88e4a0332b044f64e558452395280bc9cd143a25944cf50158efa28d2809c3870679404610d82b6a01f004c00f500d845229ca805ca3f06b627c2804c3171779401e40887c8a00b03047f55003863a3482800cc09146d14d62748535095d3ffe0f486828957138c23a84aa9ffb082415b4ffb9366266c7fcc88b14313fd66658ff5145d3fde14081e69feb28d438d8a389fe72a144c34ff185c20b643884fef90361f227f6c9d9181227727f5c17302c13f9e7f389c89fd308140f34fe79382271c77189bc9fcb1c743d04fe3827e05040bc80f29fc328342c48a189fbf199c5054fdd947628e451a89b71fb71db47ecc6671c9d3f5e4e889d516f23f564ea858913a53f4670e8fd09fa712ec5da4fd18d06336c4e381f913613f3e30f8be29f9b27b47e5cb77138d3f265608a329f8f3f0c4014fc58efa28ca7e1c77d14513f065018fc11471257651789b712ba27327e0ca1d1dc628d27dfca191f7616e27decba914613eee25d89fe9c2b28e451a8e15145d387632f8e1c9f730c143794fb786760d041c380f09f6b19843414fb38d8e26a27d8ca1b142a28645408a169f5f27245c189c69f5b0c545424e35947628e451a8a81145d354671a87d5083e35427d5ca95069d2a0e2888a828fef1fdc4624fa980ee144466f4fa78e221d0c4218f379d2e3cda0d1c1a903460eea7d2c2dd0855030e0d180c302253e8e039807508093cbe40d8f2e9f431ac446949258c2e24927cfc2270f021a9277fcaaf1afa169c77f859e9f3b2f242cf858b14253e6e296847a9f3301dc7ba87be9f2f14ec7ba4b498b0a2d227cac6db1c813e4e7c780eb0a7631641fe8f91841e0d0a7c7c0eb10653e3617f825e9f1714643874f8985a61f227c3c7cb0f860abc1864f8590de20ea3ccc7990765248600b8013002a24827c1c53f00ed08fe26e823f09c13e0602784f88623099c13282ab06213dfe62980f100e208627bec37f18713dee155830e9ef3085453d86949eef131c2e14e918f1a0c043e344518a7e2034228845902fa298403b44518a7e0abc22880768e5f1e143974e219d2238823dfc0e706791ed63df87b5056d3dd61fa83f300ed3dce1f788369ee30db41b3898c9edf0fdc19d87fd056614fc3b14f6d840e1a4a7b5c61310853da6102833a9bef2b747b48df71bfb1de46ce4df7883a37dc6fe4f6995ba37dc4028b0b0c4e37f66208dfc85070a0c00a4f678cce340a7b2c3e507c601da1f8c3f107de01da5b6cb6d07de31625f7c33b17de0d02705c80f1c153d8e25d862113f130de1508c3691df0a744774f6186c60c7c1108b989ebf1e2c3c680129ebb1ac435f89ae9c5728bc36589b680d301a47154e5f80d2397a733c0691ccd29ee0348a7a9d3301a474c4e0b80d2382a744c0691d112096034882487fb01a41fe475b80d21d6a711c0691c4535c60348d70962b01a458a461980d2186270bc0691c2d2cd60348b3495fb01a457e4b5b80d22d6a5aac06916a9338e0348ce299c301a46704ced80d233b266fc06919bd00560348014802701a4009401780d2005a64ec069193931660348c588ec301a43b04c5780d2315a0bac06902e9210e034884296db01a45b64b6580d22d92565c06915952dbe0348b6e96bb01a45ae492580d2249256dc06915b52d5e0348b56953701a454d4aa580d22a92027c069009d0146034805080ef01a403b4a7d80d229f252fc06914bd3d6e1508ea09ab30ee41d981a51ab13d662c6858f15293d5e35881fb155a0a841974f558cbe1ac433f4f5380d2182430280769ea305ec72d400d81d60032606c66118193d3e158821c9e9b01a41fe87fd1e970acc1a04da180d2005c6d04e4180d2084c72086930a7a29ea7a4c41313dd3d1e72987d106a5161e32e85370b0d3a5e0348e96801b01a472d833f001a3d16158818308053d0e07383830679212642488649e8301a452f871094ff01a453f4da380d2005c6d1444f835a113a79fc0690c1e184c03b42898e2a1c3c16d82889e7b01a400a8013002e22da5b3c069101a2d9a79dc06909461a34349894d0a7e0acc03b4e538452394a471c38f102e238a28ac01d0a2a0a2a79cc0690a22180c03b4f0383463c0a79bc15907713cd613f87109e671df44e34ef58dce3bd2798c30b18e93c460d68f109e5f072c32e44718be617b40c984709e5b1b9c3e64f2b86121172794c0690f8a0c2462b4f2783520312792c7190ad21f0a4b0c96104b701a412d804e9e470e4c2244f2188320c741ab4f1f838636b278ecc0913913c6e3e282a306193c6603486490392210c3e440bb8176053278bc71918953c562b08b129e270ac41d9470980d21464288815902be01dc384808e9e2318c46d64f0f8efa1fe2786c4bb16393c2e03486e30b0a17843c18391071e013c72884f908ea2d42784c4bb0d662c72783c6e30bc213c2782c31d13713c0e06181609ae701a40098d729e03042407981429dff16340f98a6c9dfb01a400a80170026243a77dc4d11df313dc27c853509593bde02682689deb01341334ef385be35960348d648b6b1ad42da446d8f9e11b275fc239058d2dd61bc8b7498571c9c615479180d205cc03b478f8f1e025c3c84dcd8fa23732534c02714d1393e35f8a989bcb00ec7274d2d8e7e37925cac0391a59142e2858ebe86df0dbc5ca492d8d6a) (ReplayFast.packedGroup 6 0x3afe2fe8b62981743ac40ec9e11472395c4f945a98ed64292097c5a90a761a2423e84e309461b84832812f181618bc7ba881d0b86060405f833b025a03c2605cebf0c5e170c07b8f0519e642846a28c0b1345207629d9024825f13a427185a9103a43c4317812f0b86060405f80f102521972878d0eb1d7d04be27484e30b5218bc2e1833f073604bc32e5065a0c2419421c8af921de409406385a71a8a2832877c9e51792279a876c34121d71fc4862d053218a26e2627c7f10fda313c38e89dd15f227ba874c26b182e1c42873cb950d4d43961638bf113754356872877d21a943964ed8d191361438e55c89b4a1c31f0422d50df9792282a846c801211a201286ecfff21b7296c84b8802a1b3031c1a050d7939e295c4dc50d594b63ac2869c9dd058e2722868d0af1001433e13c90cd85f60ada68cc31d06d63462813d02710010a0e14181e68057145c01550cb8ee6007a864c7a305361e7a863c4bb0d5143161e889cea1872b6447050c1940a2de44fa4f8593ca2be44e941fd9f0a07f285fc1031bc942f605f803ea177102c4f250b98c3e42de7ff8800a16b323450450b38e1e0b6c38a50b194b62762857c773215b334c4ee47f780263bf400a87f6a15727241b08330a1531cb47aa50a794722eac56b50a594b62782851c0930f2542864ee8c131391427e13c8710a13b10644ed509b841e0cea84ccc0913dd425e20989cea12b0a0c388509395f222da848cb710e1d423e50e8b7914053c1618a8f04a11b1df48444bab883227824a4c14312922eac09f4427884e2762845c9e1081a27ca844c9db081a27b27e4c9df08323f2283cc1f91399415e2fe8b50a0a3278451d89b713e60dac2059050968b313c3f84427881627aa1d7d04f0fe22e3462741318812109c09883af20ae2d1436b9040a0db27fc50c8fe11846266a820c8031fff1dcc3be8a30968b17f45a24bcd870a0cf25a2c427075e415c23b81310a7611f425786e30d5a2d145e690429f7318c42b34bcd87de2f325a2c409168a01da1d7c131084e14ec1d78fb920821a247ff8ddca0833ee429d8131075e109c2568fff9d963d4a7dcc53b02623ee434490789f7314ec09883af08fa1ab4256860720850ebe36b86e3095104c60988fff092e1a242139057208211dc29d906d0c0601dc1d787d887630b6416982b6875f18bc2fd83b1075e0adc1698fb90855420638e89eea0db3ffc34484270262415c820847508ee14ec301807720da17ec1d883af056e1f048404b4582b22d142fd4fff884e04c47ff905788ee1c547f88a4d076217ec0d690569fff18047ff847d0d5a410a7d8cff51f6219fc81e508786c227127ffc5fd1ffd42164f58b771389420e13f87149fff14ec2578427026211dc23a853509d611f43568fcf0bf6180c1d8807714de3ffa840c7b5056e3e243d990778ace005a7ffc3af07623ffc79790810fb13ffe3ec8e1d081241dc7e382d31ffe0ada098c5fd026141060d69040a10304342e15077885606a40d685c2a0eb2ddc4f74ff393e2272c276cb77147504c62d484270a7611f43568b5116c61a2427684e90dc21b64301807702623b2e7f8827f0e221c5428b8792826318043018409026241dc7ee8cf320ea3ebc3f89067100a187c21e8ff303963b2a7f9c5a7065203547f9507f93ce41a64e08b77143904c63008e971d3241a41a0843d103a04c41cd507d9792247283dc1a91ae541de51989b5201a28da83acfaf16ee406281cc27f056d04c6098865c884f14ec81c8689084e3fc483b907520f317f46ee488b934626e44ea888b131541de00e903719ba06b400b50758bfa109c81c8ff116c61b6483a8d7b8bea1c3c2b287928b5316a46bd507596c635ec271842d035241ce2e187d8a0e3277c60989caa0df0dac54250378036146481b4b5d901a2d72836c6310c8619047c48016a0d7180c03b44279f9e109a834c62f0fb1411650885891439109e8228426a0cf2b045055065887240841638bc9137d418e3f889e1142228ec4e6899f062e2dd2830ca111792287282fc8d120b72b0451a503f8302416a816c095207d109e2fe84268a3b2754080898a884f40e43448b631af6138c27486e10db2109a21cc9d31faa167a213c53b084e10e40c0851d087a40b421fcf75067510f621e843f0cb910e621386030a3a10e4816505d93a60b1c4df505b83060d0282cc8d1056d415e2b28016a0ab0a9c38a5053878e0f044dd505193c236d44db504f93b22be44f54e359fea1fb471a4f8985c23e22826cf750679412e40b8d2ea07317f481c451da092170c28e81a9207d41262e18f030bf5411e4f089f3126226da822c01b08ee40da821ce1d1c2b3fd470a5041812a069428e85faa07f025c21650078612401a81ecbc9141140e62048b45207140ee7fa87eca0732dc45a8801b206f40dc2fd4e158fda385281bc177034a058281ace97068140065169001147540ce1b68996a063244c00f900d1185407e7f08589203d40be51a8ab9136d40b68169003138140b618a82c72057276c7ea8c50a00726e44e39003137d3ac675889a28a5f14bc23b84a6a0532b5c51c50278ee6277275fc9e1136e3afc4e650259eea0d02811c9df13960c5c1d3502193aa0b1c4e0501f8e3a285a46ccd9f11b140767ea89d513a2308c4c54ee3941628144fa8ee31419406e7ea89d51796))))) (q (q (q (ReplayFast.packedGroup 6 0x17fc301813500ed0c4e264812e847f0ac41db41358d2a085449a82b10766102482d840915823f32097c01702ba17ea086c601026a17f429d812f095e04343749161095a006c275853516e2190c35685fb0c06058404a819d2212197440c83af205d04d62fe853b025e04348b08b7108fa1ab430180772106410a086c53b0bfa04bc25686430c062dc42fd801b095e13ac29a86d308fa04340b09049012a067432e8135199e442209ac6ad1c3a3ec440d84e2821b04343ec413193e20f444e5410d8a7617f40978b71095a190c30180772106387425784eb0a6a1b4c098847d0d5a170c70a85fb021a00743568f2f0dce08cc7e38c930f5e2d240948a8d1fa22572097c7b50bfa04d409784970c8608fc30684770bf63c0c3eb853b22c22d5436f801b02c2024c189801d033a025453f868922120a3415b83fd01e6014c3ef813b2202222a3dac53b0c8617f409a812f08ee125c11f91610dbe006c09886ad0bf605dc0b08077012a067488487b51032161c3f38457055a116a3dacc4f205d10e63ef87dd0b0d08fe3008135025e11dc32185fb003605dc0b08093012a14ec03b85fd092e11d400e8689026211f411f86f322120a343da906108722be4877830520b11ed629d817702c2067403b8f030b8617443278eaf0f6a0c1422c9025077a418a3dacc0b1f6e313c5d5905e847f04d409784770c8617ec00d817702c206742fe853b00ee125c23a8689026211f436d823f1a5a293453787b10f660a9c32e845909c6174475790ed20a108fe2fd817702c2024c04a8795047e1f62271d06108722be4877423f8a7605dc03b8f030b86193c32685d11a5e1f247579051055a43b209ac23f0d1217f4321853b026204d436f86dd1bba14bc00d84750bf605dc0ae8077210613a427183ef0fba2d6a271c177003603cc3c780530d5a1f5c06184e31eca433400b85670ad2193432a813b0fca41b41728fff0f4513a674b90a489c71ed47e041358c0214ec098813500ee05647334135847e190c098813509c613a48b6878f1fb645942b34fdb826208fc09a849722da3f6c03885fd0d12190c29d847d1772420483087b5219a41f40ae915f011941f600a907d12414206370849709d645a48b38fdc826b04c432185fd0a7601c429784a7047e1bcc841878f05860574840801b08ea04d43de508188ea01c429d8f65229e0c1400b85670ca641ce32a84588f7b1ed451c88b913e51ed63f887ed1f5e3f341e89080847f1b5c34485fd0c8614ec36c852f094e006c23a85fb02ee057403b8135047e0fbc5ad87bd0f5e45ac3da41358d1240d474c80f1026a04b4839423f8bfa14ec36c852f0c86129c2fd817700ee420c0ae8475003a1b6c3cb8689026211f435685eb21be16bc119916f19261dac3d9902f0fe20ef415b828f08be09ac13b823f0a82005a11fc7f11f9a199c57f8d610d461c1c28288a3113e226c83b84c1115236f411f85a7004605bc5c25077845226a2649c5fb02ba41dc8b98c93002d437e2fe86d90a5e14ec32184a70bf605dc03b90830d1204c423e86ad20c245c48ba876b21be45e64e0917796ee279a86fd0df14ea2f244fa51758a76190c2fd817700ee057423a907722e6005c13b9058a2e715f47dc50778f820bf483b51718a7601dc36d916f90360c247b2845908aa072c1cc516784f6459a8b6d165210545ae13b9076a2d3010c01f85c284373d9413f8c8b0436458a8b3c8d1076545962fc82c2a2c70c247b282b6a2c31b5c37184aea2b326cc1148fbca2073d941db4b55901a2d523f2c4590fca114a6a9c9d1134e24c44f145f78bee399a321c64322c242e2321c53b0c0601dc32086432206456417e8d530f9145868818d531499440e2fb853b0262399c881515f84f60eea5dfc9e1143a2efc508515d81e225128adc385067545663188633002d455e5068a1917aa266a8a9c3e1070a454a8aac2ad0765454e1d982cf08a945464fe89b1138e282c3668998a29f1a2424d90cd9eca433403b514d860611625c9cb931321452e4df81f9135145267b283b2a28f0f4437f514587c643328a1c80522262f1c7a4514197922862866c277219944fe20989f0a27b2f544c6513b93f628545e88a08a2730d9c1b589a4a26f0b3c1d9513584ee0eca899c8010efa444a898cfff148944be50b8bd5133144b65dd89b0a25705fc72251298efa26c2893c41313d944965788ef0a2470d745c9512184f6079a88fc31518a141e683c89b6a23b2e3c4f1511b850e0eea7edd10302623f6c29d85ab1ea62a3674b8a8d20693f1e4f584131f8d44661f08968a22f104c88ac9eb0e4627b2889caf113d93f6e88181310a762d445b18e970dba1b641da815f1fb544467e18800a21f26ac7878a16a21b3fdc11887f69fef3fdc00a510b9d3e0244884c70f21661e4a7edc6890dc2128474b903507660ed43c8827f04f6245446189131fb6007a883c08f012202343fb5105945e28e44db87730ff143e63f090f905620cf2881c12f20ad44067ff8a5a825f17f409750ff858e43f66a289c8a1f71dcc35450f98fc20cfa87bca99134143d616389a1126226ea879c9ed126226c2097c12f0dba2d8a878c93113d53fee7fd89c8a14b0d0419d838b01e104be300812e9d7f24c44d4412fa0ae04bc36c8ebea14343ac4f0412f825e28dc3b9906594b6277a097d057025e) (ReplayFast.packedGroup 6 0x153c716884d1b1237943ea80b31765417e2a78bde9f933f2473ec74518c133f601586f10d5a33f473e85fd20bd2f96356847d17ca043282fc9b11452387482f8b57222532be1528caea0bf282c51a8977127e2404595880510021e246db90b90062417a877cbcf06922ef2018c8d7006139f667e802b1452387437886011cf943b661b892c9cfb28d44d886ad0bfa39f2874c2290d4e0d54873c4b101ee170a871c7ff153139f61b58a0b12fa240449f89771cfa417e82f89eca1bf18ac527908114ed417e6db8bff20bd03365428229063e0332840ce8d0fe139f6505897d1b6e240449f89771cfa2c2c84050d58012088c866c4c10d4d42e624687370cfd42061148f61019b0d540cb80cc9cfb282c480893f12ee1ffc73e507d8a963a9267ed07d19fa42045ab8b8f134942065c689b699fb1df467e507d805626bc47fc6ad157122ee40d83cf83962d220fbc1f906ee1a0c2428e770a5623fc836878703ee105c1e741f786ee310445d873d00c23d5c18d81f6879f30dc39e88bb117e310441f8021079e10ca836c1f906ee1a0c24288ff1bd61a8c35288011006153c0cc8e2d172a3624008506b862a1f52832c1d90e0d123e40086a3100638b42308891091d417e7e4876b1cf93f2640d85851ef334bc6304e7d90021a8c6f588030a9e06640664db1953226ba653c0751ef1309e3be89da84b3296c4ee402b8c0200aa0abc62f0b9a170a015c25902ae28dc3b9802b20c915b64b589331099096601581570d5a096426986e10ada296c85787ff063a1dcc83789b2958719a4351456d93ba268c7e487731c9e1f442b64a9193463f644ed425984b200ac0ab86870de6429c1098ca684b300ac0ab86ad04b2134c37090d31e0a33cc87f856d9246256c4d187731c9e08a44ba8ebb100219a41a986a90b6e153c561425982ae15b401582591e0a10644018d931aae0f1c743871920bd09660158f0502ae1ab44e889dd0ee6200c2f4825913a9196617987a28bd312ec6138c8084b3055c01586f30ada1a1c12c89d30bd2357c7a945e984223d4a12cc02b02ae27743b989b91006104c4e7840913c215b45ff815706c21bcc01586871cfa17a434a81e9040e096412a8cd706662f8445b83bd018e262c084845508a6196409f456d8056055c54886ad0dc217ac880856c95a70d844df456d9ffe248c4ad89e113a227744ed8ad30e3a1e7c40088030ada108420f884c95231ab486a47bd84520dac1a941578f7a1cfc36d802b0d0e2a4434a8215041a0a24288851900ee36c44da89df122a055c07180c501ee1f6418e8229021226741b483529b631a1c54887bd0e7e1a5410a802b041a1b6436d86ad0fb207a414485190a2201dc8358db111860c7420c815701c6031407b810919d20d426d8c36b0512144403b851903d236c4835c9d1134622dc7e4815701c608a406287d90212091c022898a952300ac3de873f152241ac51d5059905e22bc82c506b9396277c18b83c70832417e87483a4952300ac3de873f0db61a1c3568a90a0b7065c82d4e5d8cd63972548d05f1522296a82fcf0519e6430c491895b134626e41148a8506a6107c82f8a918ed62a4282fc8010d4a37ac3548e2d0cd2208c0578a8ea0b70634092505989ba137c29385728f7b00ac36d86ad0f7935861e483cb073e358468450518a4201da7e4c36b13451a1e343810c8f7b43547e4402b80561ef4824c74b18c13ec620989f294d7201440087731e911ef63de8fb100563f6c1f482a914d5410e1f18a608f7b3ec40158fdb00560aa43de8fb107c629ae7ff8a6a9fb714fc3b247bd8f7a3ec601587190d5a1cfc36d87ed205d3e6618182e29adb16246114b5b940612ec50e47af926a1c422faca330d5a438a015c601005504d610a8a7e80571ebc09a8b5b005617d48844b5b821a04d43d786951cfa2d6c8858f990a22145c143820b0e2201dc3c98ff11ad92d6e0af8f030bf63b2c7f885110a2e01dc5ad80129f33043473e8091011e1e4c388827f18c139f628c847b0e1e158c88447af826a42e473e810d0d2a04d47ff84fd0426083410a8f030f5e17e437987d91fba1fc41de83b30516023c79cc4c508f539f673e8c609e2728d45fe8a389cfb39f408682110d293c0e0af8eaf8586318273ec1351cfa3ffc27e4e7d9cfa04d449a83b3077a1fc47ee4a5594aa024273ec10d0d2938561f18b25224137be1c18f9896b706a45ad4da18026368209ac10d026a1a54696c21518c12d6e0c080c4847f16246104135826a324c5aa86db021a1a5449a87110e2a1dac4018409126a08fc5ad4c938f1a39f2630c5ff20d5313e2e88f2e96b724d400a8f13042d2d5628b878b0e1d08fe0ae823f1e7112ce211914c826b2d6c09a86d90db61ab430f8801100a2cac3be8977120227f450b89b1096612ec6308b5516f1302e1eb8dee96b718bc09a4b55832a1f3c2ca90e6949b329471b488b842a40d23dac2150d290bde620887b05ed07b655c891283bf07b418c822303bd144e28980168f5f17ec2988e970da70ed41dc82d90515190e80c88031e662b045bb8a3489d726dc51d89f3139a0dec7d644e38562101a189c15f14b904d609a83130fb10ede2be843c86271b6c08685ff1eca180c03b86950416085449a916f07721024211815f0bf20edc189847a876f232448a88c306d63eb209ac10d0db6)) (q (ReplayFast.packedGroup 6 0xef412b8519206e2d5485984590386005a12bd0eb060e095c0e186551ebe3fbc754878b0f1a005212bc30721d6206c3f883bd0c3e1b9c356845908ba102412b88031616433c782842d205a1dac0c28b4d09963fbc32685c30cbe25f43ea8fd50ada304c2c489be9ebf070c32a8f5f1fdd418e1c681cb08b93aa675488b69f0b146449c4ec9a2d209f606f8eda808317ac356801104721b9c101828f064e09f4107830711a2010415b827916aa3e1400b427d921a252c4c18a031422278432f848b17822f242cf87d31ce207440e988d30ffe154c3c483ab03262132020c20f060e0a3c30f85eb11a20adc13e827900823b242fd851700263e160c28f851036070c4154f859f0a418c32f905f12fa2b3c3f68737091636f476b8f791615418e4e88af913c53b260608340808322dc0468091007a010457c825f07023bc2101c02b00221b9c10187190e8a3d4c5ff8a2f14db280c7648a10840700ac53680110c3e17d410189c4a0c3144474f4203945e17fc6308fc904fe2ddc3f889eb077a458c60f820311893fce0c0807694db17f45364f279e063c9c0094fc98a322d54649812e9e6f01cc7d44bf79e6e01da536c0110dce1ab42fa8c610cbe17fc13f830714de29b413f8a6f17ed29b67b28a6d00d52fde5fb828f047224344a58983140628444f989cd1782122c536837303e6167c1de87d31a822dec5ac8b7510622e147c5c0470a5213825fbcbf719fb27945bb89be97ef2344536c2b7183e07a41018bc1119917d6630813187d20c1c13f820f056d004600881310eb229fa008c01102622ffc51d41318c0200442fa85fd026124566768f8b122904c6830802b0de200440988a6d100a2fdc20c89de97ef17fc7b28cfd100929b60088ff289db13b44f8421b863629b2098c61f139628ec4da8a2d0bfe04c440d8fc918c21e2c3c6821b1b42277c0e183c71692418a10dd14d043504c64e581f9147604c45fb515f882a00c25fbcbf713e1453e3c384bf0d45452e4bf8947121236144025061802200ac51689b50de2197c830914aa29b108c2128da0a29727c42ff8a3b22962be44ef514b9d2e318413f8a6f183e0ee448a85f91d3d44064e28a2f21db2ddc4f550e999a627627fec27d1ff9438e28c8f38a1ab3d943c840118bfa00421a3c3470fa9381e5bb89b89b47027c050843499fb10243c840118c0200422a1c0131b4501962a186a2802301940158cfd0de2004451785ff21aa381c4f550d59a362764402840911a21e42008c065005633f43788011136e435470389a4a1ab254c48d88dd10021e1c3c48e61019a2012836cb2b1a12201264dcf65193536166fc8d0880230dac00841f78f1a0c0c2118f1908b100460158cfd0de201946c281f700222794703cbe71f91004632f8801100a1dac7e489f3002243bc4f34011900a102459586ad0cbe417c2ff84d30b5e004466c89bb11273a5c3c8c3b50766056467a41f78d5a346c747865f20be2b3c2ff81f71422274c73c8db710022cac402876b0812105c5278a7702ca210c03b8d6b058609fc0af8a6f123907de21786ad0cbe417c56785ff0dea1e5c3c88db703ee43b23c8c6ad0bfe1e5c2178e8f0cbe417c56786f51656201406681f78f2207dc4e640cd9cf200c2032c60100ca00ac67e86f1019a26dc4d48e0712a61ab42f583671125381e4a9891b11ba1e5c35685eb031a224e4d28fc918c21dac1478f79100506364be8e7911ae39847bc883f14ee2c2c4418a4f05ea063421a448f949e235c53b40cd80561bc4032865f0c3e33f4356848f0bfe381c0668e8f20c227cc3c8837b112541863568c1b1f913a3e113878911a51e46204908b1d2e0ecc64583b504fe08643c883409127197c82f8acf0c3e43b48748a1d0c52284450e88930c563a3c53c48939422123483040cd8d5a03344494e078b0a36141bd837f12be45344a74d85814202743568dc6819b1ab44be8db70bd63de4585836b1b6e1ab432f905f159e033267ac27f00ed224e73c897d1b6e2b3c2c2865f0c3e33d4449837b06fe27944c88e071e5d224e401876b1616259c82f85851b0a28143158a4f14ee059442188d71125361630f90e899eb197c871448f8d5a197c82f8acf0dea1e5c6c2848f139a284483681f70ed63f244f9448f8d5a197c82f8cf5091d417e01d80390d4d33d62f58db71ef2200c3b58b0b12fa2b3c7e48cf50199004632f90b91b6e2b3c0fc8ca50d0629dc5c2883b090a226486a8d410022209a7bcc65f217225f456787ff0332234c35180390a9e3b5a6c2c95706ee361276bd0df1099123e356897d0b0a197c26989bf2296259c73b8e790d061c64247876b16ee224e4f2881b1ef101960158cfd0de226bc032889313b22d5c87848938e8229fc13f83ef14de307c4628c8b16aa324c1dc81a50029019651786ad22021ea433586690f9e17ac4498ed700c91ea63c487a89daf154c82f48938fa206640cb88030d3a0d5a032c585141224ec4b988fd0c3e134c4268847107a40f4449882710d2018403284910b46032c4cb81b70bc63cbc4f5837b1dad440630f858522020dec1bf89eb132e45362f18f2ea20317ac35688fd12e624ec504910110061e24585914d207a0a3c6304ecd85d63b328a6c61f142a43a62e690e8a07b282449d897311fa437c81e91138a561fb2880c7ff033237ac35286a3044e) (q (ReplayFast.packedGroup 6 0x29ee1b6899a850717341c081cb009a2d2c0a18109217a081453d89dd1fd63c8457b821f050529ee5508517221925460cb890512f6134c11c89511336416c090856d0096034c6f349518b9a0e040e5804d1696050c85e8d0f06aa08144ee821f04af0a1c0f3421b917228e2066c5fd019906365838a2a819b004401586ad031a187c31780cd145628bc4f58a150ee62542066c65f1b72417c8a78acf0cbe20044028d750ee61e244bd8a390ada03320c6c18d005644040c680110d5a323432f8c61051e29ec6dc8589179200a424684851766417c32f82570faa260c4e68319043529ee2d7865f0bd6417c12b8a3913061dcc56f8c63100635ac400425798121fc44f783d1139106360158d8f031a413c517418d802232346c7802b0dda1ab42f582571b72063453d4b9f82f205ec19e4a7b98c22ecc1078b9e84af17ac356801100561bb46c78c8d031a1bac32f8c6104ae083c08a8a7a831b08e41ac8cd9214e197c82f8acf181225ec0c689ee94f7370419d815711a212c456f8a3884af318401580110dd617342ff86ed17ca3c7c86e8387041e438c764833b14f6234412b4f1f9316263457c899e92a328242c48abf12a2200440184152079363e01580110dda363c77f85ff20823a5c74c903508120e1c78183b51e2f05640784eff841e31826dcca19181228726c7c6030bfe318474b820f04fe307c7db4d858e8641826aac27f0771351e16c83b49a7f0acc53d4cfd8f1a1c42389c8430f1a1c4a5d1cf650846116248acd470fa923b600c80f0913f0e04107825e8d0321040ec40118c020042196c3bf06e610c2020c9d5062e2702018c5950fa90046018804100221b9c01586ad0bfa0cb22b6c7390d02142614e87ee865b4444196901510010cb670e8801100a2cac3be8789081225dc49f890113fa282c6258739019a0cb46aa89ec8a0b34fc4dc40318bfa00c2239c0a3013a25ac25d84de80631bd4020802b00221b9c35685eb0a0a24244a3897f145a280451d8a0f165600c44e583138916197c55790b91c7e32940f98b851076227c6a085090faa0c6c41384b508e500c651d8a0f0062283c32f89df0d5a2cac85c896d229500c651d86ad0dce280432f8b2b09162abc85c867f053e1c644bf894712122004402876b0f1210240188915062627c2282c0410056004437382390f2e1ab42828ba321d21bd432f856d11da33f44e98c13137d33f632f8b2b09162f040138e7916fa36f482f88050e72363c6c289b891db23b4495896313a226f473c896d194a41b25d1cba3145e2004402876b081233b478188c50a322ffc3874ba38dea1b9c11c87970d5a197c5d1856d940628444e68bc103f615b25d1c65f0dce1ab42ff897d165620044028ba320be1dac6dc806b19f93aa65bb89e49b7310245678e790cbe122c5e08b7d1b7a0a7c38c80cd1b1e26ec1858f6510363fbc1d984590afa0a1478f4d8f994a07cc5c28d410faa358619585a2974726f42048963125623b471f80cd21aa278a282c041002214145d18805081235548454ba38a0a010401580111746201420484271aab17fc6194ba39ac2141402080110dce1ab42ff8ba300ee05945958801100a1e242048c331b1e35544e94d8f8cbe122c5e080271cf22df46de905f0e7234246c74ba3851e2cac40088050f1210245d18d8f1a36249c4af88e91cf236126c7c8e51246256c06689ce97470c1c5d14d618a0a010400886e713a217fc68d880513c61024619c30b0702206c7ba845497470e041f9881b08a91416008813100822004402876b08123cdc4494041805601045168a3b0a0a2e3451945a98916336a282c5fd008228ec2d4850520e129b660989de8a0b39f463080410b5228ec008820f060e01c428289de8b5301045078a3b00221b9c500802b145a25fc4a389090d5a16a44e5865f2172197c71f848b1dfd17d62d3859f01ae2e8a2d4c041141e00443738a01005628b478b85f5002104c63a281308a0b234457c85a913e101062fe8040875f276c60989c6808301040158e1d00221b9c35685eb075e23f44b9893b1f8627ec5148a2f17522ed456082c90a9e12d4716884f10da1fb43f8872b0e5235842829064875f00ac0208e1d00221b9c3568a6d1b1e38741968b8d186638744fe8bc103d20eba536c0410056387400886e704721e5c3568a6d121a252c4c18a35140628445d48bb515822f042458ea894db0cb4619839d0bd62e343f889fd077a2f040f48a6c9b1f24344a58983146a280c50889e11782122c5d48bb5158207442a78d8f1b7130ce5c68a0a875f2e3446883af13fa282c1c0848b18653aa616481d11b1e38b26b5c2c90a9e2dee0cc884c865b2e343f889fd1416271c557848b065a169a536c327171a1fb43f88977127e24044fe8a0b0e6e122c2d380c702de0d0c7ad83590319010601580410e3229b43f68a2e94db01043a2871900221b9c7a987ed14d922f65aa88bd002901060208c60917b1e3484a4203903620aa020c203005600440208a2f13b222f460989c4917b17f41838071041e234482785a98702206c415906306863d7c07840418bfa010212bc5a91ad5010614782030dea004437382390f2e1ab402082570adb24344a58a031422273432f848b1782167c0f9858f0b1a209c6a08b7b117a20c42d3873d01aa3e2a12bc3070c3e17ac87587f11036) (ReplayFast.packedGroup 6 0x2ddc4c650bb93ca264485d8a051e4b0c741b28a8899b71acc66d4f0d856201da6f4c65f09161acc7868de90cfe1dac792516d818205cc0784a938fa62a4c19e516b95f226ea5dfca2f0cbe2efa8b3c53f0a6e1f3237fc3c70dfd31161fa8c44a1cb1b044d750d7937e271462589bca0c341844ee4f79938a1c6c4e343138c020c4a653cca7101a3d7e1c28f6e994f20247bc4313a1ae17f465380111ebe1b7c36e805306261ab48b3916521a640843b990e5058e268c5f489d0a2cf459c163901ca2cf43fc4dc5165903217940e583910b0e02542df50e5a1ca26e2701ca39145e280c7018a1c9ebf17f47af50e9981243a2872c77321c945865068a2b189627fa8a6c2dd046d44463b98a2aa147025485150f18a7e1da2877ca2f20f22ab2653c5fd194d403e00a900e994f00447af86870fc2329c6304f5f80221f5c7af8a1d145e0c4c51c80110d5a1dcc7868a030dd20c4c8824f5f9ebe0c4c874ca2b0ee642c27afc3131fda197c75fcc091f192eb60098f5e9293059403b431380221b9436b86e30626280c51789b70cbe1f5c72a8a1c91b703ac1c585df12910c4e2fe83128b5312ec32f8e52862700443eb86d70626276436b8a09142a162437189fb09761b944d78b97132e438487843138b520c4c46d90ea928326ac4f389411381236e008865f0dc61f5c37286ad11b627544d189d104522eb246dc0110dca16a437187d706261ab46a988db135624c44f348db8cbe12ec75f90e9148a1dac87788db172e261a46dc8db12622632877c38b21de180c20143138cbe004437187d70bfe1bd435685eb222223944ad89d513a6248c4e88d97229a0c4c4dc514d870a3dd4654511180221b8c3eb85ff0dca1ab48a586e51e0a4384888865f0dca2ef4891c9a920ee26fc8918990a1c3205437186e500a60e440e585e5028219742df81a921c1452e40a8053070a3dd4886914b131e269c4fb810104523c828a5d0ef222326ac6da8992a21b072c2f281410b7e06a422b50ef8976197c6548e53135143a62c48ebe91f723ec4d550d78fae00426dac41906d236d27e8c48b1fa12fae5058a09135226fc3918bea8b53004437286d70dc61ab43eb85fd21ae27dc50e8a17140a16a450a50e38832274a86bce1d21ae291486fc9a7157227f286bd0b70efa12ec72989b0a19f387452250b78efa27f275fcebf13c942be15582b108b142561ae89caa0db084415b454181ae1502830c9ef126226ca826c9e5177a279a55ac43108660aec0c38ab4a07b197c4e24fe984623fa281bc5630abe11ec0484a91952227743b689daa0130c7467b4a7d8a2e2da2201ca7d054e100a802c1a1035205026b5cd6b05e53fae1c0904c9f2f0e0419e4f8d9fc22e6a7c5c30508a52e4e83b8b929b770f0476783a50e3236ea7bccad514fd3d7e00a801711893cde6d1895e9e3f1a9c1a587d49e2f26fc4d48cf113c93b5e5228a149d9326bc4f5893113b1246686b90530fdd232648788c916ee24622dac7d30b69363e084803e857b1ddc46982bd0f4115060678a6885af150416b4d6b90ea220a646c65f155a29a433f4c25a012286a5f2c61714bd2dee1b3841118492b3e4f28b8f141525465c789988dd7296c4dc465984fe307a16bc60b07e21ff20f2c2d703ca08da2a0c60d14bd0cae2f1838701ce071c22440118c020042141c9ef171e28c2127c8830cb103361958682817b426c03b402b9f1e3e5c4b44011802200ac1418a2b0ee62004141802b00221bb43759001019a150450a80bd138a093c4cb85fd17022822127c38d0bc601340e58143028202fc2fe860301e502f6141802b00221bb43759001019a150450a8a2b0ee61ab412785fd145628544cb862b141216243b98803081225cc47e90b1020232ac4ba83e1076a00b46f281450642032c05e424f87021ab42fe81cb0bc6013450481430282162406380f70b4600b423e84b1100613cc56784090afe093c7ba84528a8328ac3b988010b5e28bc5158773127625cc47e82390d5a17ac4a889c50a82265c1bc8e8b062a03445bd85fd14112dee3b9880303320de418a8cab12ea2f8442681ff0a8a21c4399883e8a8327142e685af127625cc2f5838d039601340a18141210e031c085831506620ef440189751d76102442684530a820bfc6b949518bfa28ac3b9880308122544858838107c23bfc1da8f031e2e0d0a4a8c803033210241c085cd0b5e24ec4b985eb039601340a090b1021625d41f083b5109a25442a08d7292a30bfc0e5804d0286114c2119004850700441418dd50bfa254257bc2311f1925460088c8d050628e44c1890d0cbe033401590010dd61bb456f8c630962153c4a889cd15ee260c4a585eb0b5e055c07b8aa1045e2dea4a8ca390ee6254257bcdb90c5612f457b4acf8bc62b3a57bc8e715292b3e1c081cb009a050c27980e70ad215fc3d1807705ca227a4a8c38114b6278477f811c850717f4008802b0dd60a0c32f8be5100242dc402840912a2323432f90ef1b7125463b590e3215e33b47819106850700446468c09128624144bd865f019a00ac80086eb0dda1ab42f58b8d1cf228c45f2897d12a21e1c3ff8283139238fc76b819715430d845c849518cbe200c2b68f78850730244a1890512f6197c3b587870ffe0a0c6dc856d21bd0a0e4a1897b0bd616bc871884d030a065c01089510506)))) (q (q (ReplayFast.packedGroup 6 0x1c6439f8a351d9e27b2128c5e1102a1b8c3f48585167e1f3434780150556094410b43c186b2197c51783c113d5460639f8b3e9e4b1b94792517da2fa274c4ea83271e0a2ef28bfcbd113a10e561ca87e8a2fb02ac276517b9b761b8c8bac5e10b0a238c82ec04f1d8536ee37f81cb072217948a9917a97d743845088a0517d642d482e86df1b752fae5028beb14121b5c6ddc6ff1b752fae3388beb22ea1bfc0e583910bca45ee37280530b7d45d633880511d121b9458fc38f163e238a5f5c3030dc6178463a88e30f1a2faa59fc8150dc6161459f4a6d860229b28b8cb5d16ce38728b1cb071431454e1c885e70f054386009801721c123360098017002a2332870c0151239388e3b68a0a991b35f46464c25864e43aa536c6e50f8913b60b084ed184a17ac32f8a2d0cce388c5368a3a9efb0c141088ef689db18040b084ec984b05845078c2513bd3d0e06b85a08e631cc40fd8aac8bd31af42f44c9f8daa3df2228c451193d0fd61fa8f42a01b1aec8064f93870e3e4a7d5c58b0be52b564078ad518ad3c9e30a8ada9e330d4408281031f552c262a98b08963f206c58f4ddb82be3c9a366c0a11bb511b601d846c8c9f193c36642bd8d5e0af2738d0e10dfd0bde05082f68ff7009c73847f7802e1fda228c7fb08a11c2638587088c97192c78c4f4d80ea3d327a3c2291e8d452e358897c82371b0408d422b8cd608aa83ec42322a53a3e35a8e8ea03f01d48b14a8d80ea2a32805c59b203d3e7e3338f9e9e53206c794471380e21c4a44fc305113d077e33581dea00f1d648034f078b0a3c1a4bcc37712f1388e4098e228a47148c83e4ea5864e402a28ac0970a29385e2918ea4833b204c70b4171833a05c265ec477197901a615a80689def0e3477b5147813e028421b50fd8e8e1a3a115c77704561a923c0c781045e2bfa5aac73f16a905863008160a0a71d1c3468a8995121a3a815ce1d0fa9407610a868e9f1b0c1c7c0cc170f8905863eb81609e473c8c36086b913653c8e4ff86bb134d111e72b821304d2099417f823686af2e3c4ed416186ae058422383851e4617fc7ba4f239a5a0cea744c9d3140a264483b81011e41395e1068e889c9314ec346444782c20d5c18986ff088e278450e89cd133e0d7c5d8444786261bfc7828e49088e0c4c37f88191b76395c4dc898b06be04046b689d10bc21fa41c788851345395e60990fc888f0c4c37f8f0509ce111c724ca0513aa27044c983c71dbd139e37f873f177e2d5434685e10b0a392c2738f80888f3c1481583130dfe36ec2c48f05088e31444e344478b120c4c37f8419088e38c662889989b7726fc8718965132120762f38f2289cf205c471830b09ce1f320b0c357062605844f08a11143a27cc2c4881d1b76355c5f84dbb943a205478b8e071406308c4cf481d82c2207440a8161139a28441898dba977f2efc6e74dbb93e627841df8e31133e411c68ac5e51e4905861ab81611a2a36ec4e788b913b936ee1ab81611a2a451c1ab81611a2a414c6dd87d11cae3e326ddc41917e21dac6dd4d158626205478b8e07203a34544f289e7131a35b44f14d159a2a33341e0c40d078210c4767880305ca1c647244e078bca0e2c3f4416182c2381c8a38b771cae2722703ce07139d451e6ba8a5aa1d3342c5f850539ffe2fc20b0c16106ad373e39f868d0d1e14bc6e7416186263c5c0b091789e4b0e4c3f441619e0a42ec63480c302c23c944e789e5131a26ec8298ede82c320542f287e90726014c09d81c703821d840b0868d00362d8a85dc5fb18c214bc3aa868c9e4b3c944dc8ac913153c96792900996ee262278bc8150bc216143f4865d12c2071c6308ebf954a1d8415587cc9c630c5c1b84d158712390267bc73f0d1a1a3c2978215041a0a22644c0df06792efe39f868d0d1e14bc108820705112d261098eda951314bc4a0d0b311421c521abc7d706ae2efa2e7c8150bc21fa45a4896086af1f5c1ab85cf21d228aa37fc8190bca34522e7c3570b9e3fb2366c653191213ea2e7c65f1d7e0d5e1ab83590b9e1b347858385071e0e443eb8f050dfe27644e28e31132d1bfe78286ff1372268c4c5837513a11bfe67b89c10dfe26aa366c7d706ae0d6436689d91faa273c4a0838b072626e47829147134525064ea83131316308c4e885e112c11b361ab86cd13d6102c18e8941072624c44d7494186b2285454489968d9b0d5c78b89e707821b341c5839312811b364f386cd13253c5e80485ce9cd33c143ea4b49902a16145a481371ca2322627c847520ad258640a85850cba05f463081cd012a024c4b08b618f9a1f2c3a287948d9b45d45bb83891381173e2e78385071e0e4478291231911173e3eb89d3217628244e9838b07263c5a1abc81506261fa42f085cf0bca0d5c80e437586ea1b321abc3571cd12c7e185826704d207847a7821d08ba0acc58f4357862620543f485e50bc20d5c5b08a0886af0c4c40a87e90bca17840288ae10b9e2d3c1ab917122ea33dc78285ff229545d66da89aa95c30c2c133826903c208dc16f82dd0f96195c22d435780a2264450290e3063a04041ab821f15c241da8b8c98f1bd2264a734c313102a1fa42f285cf0bc242ec7348b6196c2265c6b689fa9cd30c4c40a87e90b9e179473490ba9e4b102c7924e69902a1fa42e785e115f2279c73489e2a2df) (q (ReplayFast.packedGroup 6 0x1b5c40a83950c8e2fac1128ee785a61f2a701c0b5018618cc318861f05aa1b5c40a8e07095e2fac11282d30c821f2a5f5ce0b17d6056455284e31dc92fae3018e44816b030c319863105aa1b5c40a8d1500a22fac744830116423b9c0ac8e0305aa382c06186330c62205436b8d1500a22fac74480b5044a3f9c53640b585aa382c06188150dae34540288beb0c6618c4744830116423b9c0ac80b51fcf1c643f78fbf93e6104c80b40b5902a02d453647098e7e324a061c2d50dae205438480c3012e10ac3018c610ec231b453ec2a322a9030e16a870914fa3efc06185ff0c0631845dc91ce9adb248446690e11ada231a061c0c30dae382c40a8e89072a42ec0ac8761154a138c49a83b30c9a3e22061c0530dae382c40a85e51c0e42ec0ac80c318d22a9409d84e3126a0ecc112842b05a619543e54fbf8dae205468a805117d63a241808b210c063b9e18086d70ec201dc53682111de6098a744cef11242231c663cac91b5929f68c0873f1f922d8a384c6d702ba42ea257d0e112422f4446642d58fb612bc0c68cf7084e0b540558b5d0c8b27644ee8c0913c10b563ed818d19ee109c1c2881902c218cc318861f221a01447738beb1d120b543228a19178e285a322c589160e3efa16ac6450e120b541698ff108ba07246b842d588ae11540e482d5059e35c43884709885a1e4c66384548c8b3dd41f985110e920a22257c4af0c6218cc38488190c8a17fc300860318c20bec3fb801312424384464910d1fce473c2c48a7c85f70bec5d1510d8dfe0e440e585e50b7e1b7c0294a938722072c549417982f211727e0c81907224432701c3bd1a8d31fe13f8d710e291c2627384ae85af202c16b44af8c0212bc3848ff50fda380a384c4af0e1218042ff8c611fce014c8b28fc118fe3f9e1c786df060a084437f805104d114ce8e0868d0a6601da7e0c3851dce461263fcfc114fa3f843f68b832016282a53ecfff1e463f9c53e8a051fbe31fa53ec31518a2285c4fe8d6d133112be3848601238a17fc7b284af084a108c3fb8409182e29f2257cc610cb2322c2574edf862a3b7a8e9c99b1812265a8e2c709119335ec3018c611ae209fc76590830bf2440a384c601238a2324701870923a340dc82047098bfe318413f91cd044a10ac76591c30e122da28e6c7911cce01a42fc8714919318048e288c92399473e10a84e8a39b3f0482091cb9e922e0c89348c9919210ac8248ff0919335ec781879111264724464911b02b235c42718ddca39314646308069210540de7a48413239112be88385190bfe12bc5b4893d206e133a8e4cc0913d5471e0108432a38b180404a815d0bf617fc6308e670a5e068421c91c11c0640ec8e1cecb04fe01a41dc51c18d260acc34651bf9ffe2cca8dec12f02ba3c0c88d808c825f024c04a812e9e7b3cf42a18db5118d3c7678e89c4a3771b0455c51b9920224fc4bb8a78a36f23f449d897314f146d60268ef704ce24a40f08f4f076546ce4e68315139a267c8d8c35f17c1469e517865f234d351e6a383b8a35f27344f981f1136d46b63e687c305aa0c328d5c9fb216e1fe44d3495d942228bc501848b12b946a639189c6a34f1acc55751a58fda2ddc7e687231389468e3b0868ca3430d446879096a33f0efc1b84beb8dbe0e245f5519d86b60d8c4d04f799ef227225c8c35b172103d60bf80f4a337269455c89eca3330ad42035197995e0eca654c65f0d6632a28cac589223d464e18a8d129d6b10241358eb4a3232f544cb4fa78642209a6c2c287231e3e9c3c5801502ba0ee46c28e96a31f1e341428fa6a31b1d4c633518b80e601c43b24257841a095a8c4c071042a2a928c3ce9700ee056436951859d2e3a6419e821522da1b4a724c7531c9142ce1c591829af71d2428890b3221235ec28585fb02be442a8c1ce971d320cf410a80e700ed32d636e8cb4958712f456144dd88fa13728c0c6d71ba5103e2078de4a2ff05641dd47318d5e1cc28bec9c51e3a27320ecc1d90d4904be28c812ea2f712c427850cf900a2004204876b19d915062a0832e992f28145048c9713ea1acc86750bf862a2ef2813c519050e0232801c5e10dba1fa26dccdb914292f2e08290be96cf197c5cd4a938bca16fa213c1610c3e2d9c5498cf7137e27042138f051a42271a5b3c161138233dc319861f138a2f2c4e48c09139a2d9c8014bcb937e27042c48dbb1796262267bc161015626e44e78cf70c3e409a67bc16122f618c436b917119ee0d5a8bdc16113a618c430f860113aa27847f6917f22e31b8c72fc8150bc216143f48e5f1d85455e1c486df1c81426684c89eaa25f0e047204ca78dc239025f5c2131cae0b46134826505a208da5dfcf75067608546f740ab815605825aecb5d16ce329a549cb07139113b680689a489cf187c53543c18faa2344549418d89da187c19386330c6245f40c68f3d0cbe199c4ec89db0782409c213c6d709cd0f064ec89db064e409c8c08426831b18c4319861f078245c4193865f0cce2fac8bd8bbf031a0b1c36f86ff160e455a5dfc3271b76460c36b8bbf225d460e50a8bd113f545ee40c85e122f60b1c708c38f0dd21fa21e0c6010781063632f818c8783187c193865f0cce0f047088427884e1b5c5df90891009109e21388048783187c31886331c2217843338327102a1b8c3f483c104a2) (ReplayFast.packedGroup 6 0x193459e87b7037a1e2c73e87a6837b13343cc8f330efa285c4b289988113205436b910d00a203c404481bd05fa31b2044d0e1118e24844668dad0a86040406a835f0111043e16a8e0b016a043c0498dbb04ee133c5f587b706021dac3c68799099b2d3c87289fa86030b5405a810f04ee133c0498dbb1c161edc5f58303102a190c35684cd060201a422a835914fa1df43ccd0df1c3a3f4476b430186063fbc2c183008c870c0c40a85390f960c0632a8ba284ef0c0c40a86d704ee2c8416d9148821f0b5470580b5102a043c3b5893d099e014c4ae864d0c860c0459e878b0f321ab43d985ff1eca11541ac8a7d076609ac54d47b7937e0c543db4a9b9c3a437c3828e1d0e463b5a3ccc2d5021e02d449e8815099e014c326864306022cf43c58e1d0ed606f4636871900d211541ac879914fb4544514493d902a1b5c37f805101e2373c3ca81bd164231b47b284af998a1d82087c2d51c1602d413b84cf00a6191c32686431e06043c6418b3d0f4e396425785ff22911ede8918a048f4f15f48258c608c9b39c43198a928c8f17fc86a46438c6218cc59e44cf902a1b9458f8d1500a109de40a86d70dfe014407882770b063d9417e8ee51a190bf63aa8c6084ef1f2c0dec30918c103c640a838f15c2238a05ac0f105fa02d416d82e1076617fc74b40b585aa205405a81bd05fa03c413b82d305b2133c356918f0c86160c3db8e9717ee0ec40f48e1d1f8e46ac5578c968c870b5470580f105fa02d40de881504ee463c7c48e5905b201a460f8e032149133e29c87c51d2e2fdc60f80710ead09de2678e970b0609da267c3b5076605640af8caf21490bf607881bd05aa02d417e876b0f1a46ac7e38f09221d1336142871122fe210a17ec0f1037a0b5470580b5102a133435682fd08120b644ae84cf0f6e1c447e3864d23361c8c7e544cf88123e2438c8e7d0c8d0bf626686ad01e2025c26781bd05aa382c05a8f0304ee14d4321895d234a466a13bc81518c209dc17e87c900d20eca266c0f1037a014c16a8e0b016a20544ae84cd08120b4c3e287191cfa19368428b4f0c8f466c52b8f33100513362668093102a3c0c08986030caa1934079813b0729190e676893d011d133640a87cb05fa3182097c159233103c60de80b505aa04bc07884cd0c86191c21584e99e0617fc3018e97232e13a2323c7a7021a025426787951b0a17fc49e8e97011a1964630464385aa02d40de84cd025e03c432185830afa191c21580131de2005c00a889308262b0448946479d2e05741dc860318c232bc13f8bb92149190e40a86430c8e10ac7818a6d0f9217fc3018c610eaf0acc2744647902a02540f681a10cba17fc3018c610bca1f9c5dc84e904124572321cd850bfe39f474b88930f923f24215830d0cb20232266c2d5025e03c440a84cd0c861ec421581a10fbe1972321c4cd05aa02d40de842b02ba190c3238c61055a0a8c1dc464385aa382c09780f1099a10243db8c611e6a190a323c8150f921c6473e91ab192e312c7e344cd85aa382c05a81bd025e03c435684cd0ed60c044ae86470f1646ac64b8fd11f8d133616a8e0b016a06f409780f10d5a07b453684cd0ad215f45d68921119a1d5c87044cd902a1f2473e8e5923320ecc257cbfb1536007400a84cd22e507b60ae8eae825f187c3188633095d03c60de82d5102a07b4078842b012a057453e8795025e361404685ff18c23a5c32c4a7d9f0e160c74b83b91e360aa463040f185aa20540f68e07037a02d47058f0314da29f41808d6d18da1e2c72c8c6101e22a3253ec5390f8a3a5c44987671cb20acc85241ed837a02d416a881514fa0e540f6842b012a05742fd8c610c9a3e1c5b087950e1a0ab41dc4beb942228bc50189cd136e0dd44cf4b3d918e150c5d688cd21c20dd46d64a7d837a014c16a80b5102a17940f68409085602540e081a9027617fc3018c6101e62ee432c8843055a3e020f6c1ed14db29f418641ed9e0607b43b583010c8e31b4630806914c1191e2a187f917590c0604a91bd0f2907b67c385390f8a15f4733815d02b2150c00b8015175a210c35a81ec837b0b5440a86e51a2a01440de861f0c6218cc892830114da0e243f482670c8e0b7c3e54a6d85aa382c40a86e51a2a06f430f86310c66449402880b5167a10241128a6d0e322fac4f28a1114ae26fa5f5d01722f22fac4f18de913d52fae5ea9008967b382c40a83010dca2cf4536853917d639141dd82851cb106f616a88150dca345402881bd0602314c1c48eff04d1314e16a81bd0602024c40a86e51a2a014462982251f4a29b41318e0385663182629c2d5037a20543728d1500a2382c18086e5167a29b429c8e6717d7056403b919922692cf6049809705b63bcc1dd83b304c6056427141bd85aa20543728d15037a0e243f48b3d08563c0c77f8c52967b0254630864d060e2d820dec2d5102a1b9468a8e0b037a10ac744860318c20c1c63682a923320eca0dec2d5012a06f43ca815d0dca382c40a860318c20c1c3e282a923320ee20dec2d51cfa0b540de8409102a1b947c68c60837b057440a86e51a2a382c061cf03021e06bc0de8e44816b0b5440a86d7018618c431980b51c0635b45f58b3d044a0b4c16c8b210f8a1d545fb4b3d9fce05648b68761151a01dc2c18b3d16413f9e1da83bb1d2e0b3c5904beb8c66))) (q (ReplayFast.packedGroup 6 0x19725b5c6dd0bb63cea5aec0ed0716177c7a88142969f202c3fe8b3d8c2a0ff2594c3d11a4d2c964eb8e871385062e0c5818906a12c7e18e861a963b0e1c65349299252283a570c36513392a6e57c89dc9507043c6304a7d855e0ad422c4a61802e403a4acc52b17910a964ac86b706ce0a92489c7290e5620ea1a5c0170026005448942a59bf6235c2c4883b054a37343e884bd069529560db8434854b16245de86690cd60a940408b7a947f40fc85249619a2203624aeca0d181228222a0c5410b3d1e465418790927b3bdc0f0823692170d844e442a590762e14413890b0206387a145c2a505151c86109838706750bbe17787210f41242e62088210206242a3d3c1e90da3031c6924427884e28dc3d38a2a884f1b445c589b486230c4451b8a2b0d9227fa188c42706222802494ca01091628b2213c6c3084d2326552821100ed0d2e2de834b0d4d224e5058b83141910162c487d50cd6375c5e58bce82f7115422d8f651eea0ad40bd84048fef28145068e6b13e91ede3b08b228f4f1b2c4d9479980d23d2a3b4cb1d145d1d5e7528a3f13951a2e3708f6c8cb70d841b689888cb308441304653871a33021e3ca3913920f1c4ee464da2560ed2323ca350cc228ba27ac04f09e9190e3b58f088bef280c50e8b1b145d173e10a8d5e8a271adc35e89fe89d30c1c10782688417082c34744e38d621af44fd44c39eea25a2228c3871c8110f651789cd1cee26da213c6cf13f50c463628a2c8603359c08642fd93c22f5c4f942d9946628b43918a3a85af1b2436589a681c303842d6405d80d20acc02e42d59caa12ec3e78b9684ef3dfc4a2425185aa2792103ccef13b907b609b804e831b388c5064161891604464fb8b81131d043e13f87450e2103c613d83b881870c544e240b5902a1b9468a40ab8fae02263ed8089016a06340b08cf7084e18c440c838516ba45c480180ab0c8902d604485e1016a03c43c191530dc616141c291750c623c2c21e80c281e302d440c80890bc238440788c8707c20e1483e8f7b2006117419e8caf039645b41dc40f1816a206430080890bc238440788425084604443fb86310af210f463087e90d5a043c38c8ecb1fe904462118425081220642f08e1120060d6408886311e223eb42a141118846109421e85791192005c00a80130a86007c35d903081eb20642f08e110dfe4172078c0b50112114407881110ebe1e3c78185ff1eca399c1d9815d02b224a403b8e15228a441c07a87f683cf474c4cf41118c8e02d2087c7ed21dd03c605a80890187178440c86dd1c2217fc7b28e6706020ecc0ac8497126a01dc8218ddc816b02242f080b5102a1b8c2c287e901e2030c72f8e070c622582078c0f10c66068432e40c3811202d437180c30dc63c5c318863305fa0942078c2251dce10aa061c5cf0bfe17da05ac0b50186102482082d7022203c42ff8e970ed201c432c87568187030c05a84e9018602d404485e10dba180408781ed040e15fc25084fb03ce013a103ce9714c21d920f6c68f0d1a083410a84a1230d079e2ff90b2837b199c382412fa37e27ca087cd7b1125030e05a80890bc21ba41c487e922ae202c0618409208203c408782e105a60b7416c82610e2e083c2888768821f10ac0ae91c318c1030e05a8089021e030c8ab91d0821f178437483890fd2202c4f984132082030e2ff8892816b02d42049041011202d408780c308120b5c8d7812f037a200c6c98a571ae906f638c8ff0825f10ac04a879318c209fc59487ec821f04bc300810e825f02d42049041016a044682480f19d963182061c5e1009a0e4c802842b012e03c205ac0c30c0202d4087cdb91f7e474c81b89651e39030e0618093012e02d4044860101e2441481b9041050a17fc8e640f18bc21ba40268d1507263b0c32d85be8187030c30080b501e23ffc7df9037100503d62bc84c30a263ee2078c601016a03c43fb85171e0603d48838c8b223604bc74f40f5a39217fc3c840c3816a022430080c3046a441481b904101e21fdc78180f519160a1c08781e681eb15e431891070986305c5b540c38dd201343278d14816b02242f086dd016a03d402783950186025c3298ec2818703d405a860101121b74088823501863a2478181bc822302d40f640f5816a022436e827701260444103815f018a03d46a342078126025c188808f0462081c7fb4311892e470463042d5a27a279a13bc089016a180436e81ed01863a2478182770622081c8c582d50d262c94250912100ed0c46623827685ab462c8cc427794aa125c04840c38c0218cc0ae80c283db03c413b8e8881e318cc8de40b58c02022436e80b501e23c0c0f6828107660eec087815923321a3a0f6cd29092e023a078c6dd0c0207b411a80f11e0606f46bd80f10f22145c8e480691e06442a13bc5170c0631fc63041bd84ee0b54180849709421a2c0de809086033b9434942d59dca1a3a13bc2770d261a348c584e284ef125c2508091021e1a3c0ded1210ec9043e49a917f09c503c66d6854303e23bc205ac6dd0bc201341c980b501263c0c0898fe2816b0c4411b8207164a2fcc13440898112058430f80ab1fad022616a80b50112321c1f08385067a043c0de805122da0ee465786e501e106f637f8fc10dca014a087cd2d190d022605a82d51c16043c204842508460224267805312ba) (q (ReplayFast.packedGroup 6 0x1b6c4478c43118912de01e8a6110360c2c30f8801177620143b5834b0812192c412845911a23bf201ec21d1242007c46688c31b421dcc36787970472005c00a8013111a2204583861f22d217442e288c7123a0db46558a5b116e00f477e9107181237ec6358dad062a03445f08e8b096d00f600b8013002a1d3c6d6892501aa2e84462401f802a005c0098043007a35cc2e685c30c3e22ac583801e9157161437384f88eef1644835421d802e00540098777043a243c41287950f26007c75b8b068f270c2c3738c74843b1ddc00a8017002635943f58793007a441c185881b0b0a1b9c133826316c20e0410e47938eee22ac6cb879291571b844618da1002a005c009834b1776188445285fd123a01b4172830b003e1dbc35b8fe48f271ddc3708793111e18844008b070ed63cc453047938dc2230c6d084d3002e0054009888d110217f448e806d05ca0c2c182801f0f261adc3b98dfb0f462fd43d0857100ee1cd4455816514ed1dde4668cc1119a12ec4618da10d7a005c00a8013007a3594008877714c20c2c1338381071a36b44638c5f020225943ff8c808eef365c25d86bd111a22040198773160e3204561862b0eed01b600b8015002600f46b2826704c60d641c0838d03d236b403688c6881f0d4c1aa8321063e103a54bc1011109230e3eb8921002a004c00b88c3003e2a5c76a8eb2952f1f5c49080150026005c461801f01563b5444748c3802a005c0098043007a230c64188cc9187005c00a80131636231c54b80b511852a5e3eb892109762a5c7788e5304520d8c3e88b9896371f5c4908b1b05aa150a58dc6e516362a5c77888150bae1fa41c48cc6963702ac44787d7014e248254bcd65002e0054009803d15c6150c5d686e30dae23344628a970d5a08a458d4bad8fae248465088cd175a0c246738f530155339e4668cc1814e223a5d6cd65002e0054009803d15c61f5c49088170a861b0425d822916322ae43548bad06961dac39f87c495c71b945714ca1802a005c0098043007a320e2f08c82992f18845784c838dc6393263cc0e9038e04ea633c58509e52a5e3eb8920919701c413f8f408f231d2c79a41739c1622da0b8c3e10766005c009876b0ee61df4530834b0f2229741f0816302e201cc0b988cb0a3640d4657873f0e1d1dde0818a970d521a9c3bb8d4e9677060c30e41098ba601341c3810b02122cec021473b81a616822abc7d306f20cc221cc7d70dfe072c7388a93012a10e20e6cec3012a155c32e817d03991bee18a87d515420d3c2cc85971c65147e40c85e11c2111de03481830d2a14ec23b905500ed12ae2c587f10fda167c150816f0a562e14416806710a6225c46086fb0e76036419484ab0a3e1f5239dc007016637d237dc58b0b3e14ac245847f0e7612ac06c80b301621f5437d8faa8957167c2958d7d09562082629c00701623eac69989458a96141a13bc1ab028102fe4a280bf04ed0b9e1738434988f0ee41d981a50449307e20483b317ed24f649e8bc514092fde20c909697e7287c513872314412fae6648a129697280c2458a2e95ef104c4f4493d978a31e22e0c22909721dd435445bf8c5e339a2bac7ed0fe214940b48f5a81c3177c0704555896a12e4529453788c2130229ac6351eed14b618a8aa687df1ff41f78c568a3f39bc336873a895738ec18c866f0e7509961338265060a0872223c0770eb6319a21fc50f0e1d0bfe01f85d30bce1f6212ac38d009a24f4133403f807e01345a541299812288a01fc38d009a178c22386e10dd2004429b802b021214b421f83f70b8200fc2628b47067604a4107825500ee114c24982ff0a3e13ca21fc4ab087e0bfe29b810b0212111c37480110bc614b40b1838d009a14d417f82dd04be227c1028077007e124c2878f388a6b35cc21684c707c20ee413f828700ee00fc2498ca0887f12ac2f184470dd214dc370810b02121b9c1c6804d0ebe14d421f847d1c6914d62f1852d0a6e00ac22386e900221b84026801d098a147c27984931eea01dc107889f076208da296c38d01ce0714224451f8a6a11ec29685550a3d12ae29b810b0212178c1c6804d095610fc26284f31f36178c1c68575089207145bd4575871a039c0948bea887f00fc1028af71ae6131c2798575087d12ae29b810b02120e3402684ab025207142df8d7316f6124c01f820515ed16fe04b85bf003a124c11b8bb9913e01da2dfca49007d12ae29b802b088e1b8425585e3071a013422480e717d6124c5dc45378bc614dc07585ad0a763faa29bc5e3071a013429b81cb0b7d14de22386e10dce178c07b838d009a06a40df844901ce2fac03a85370962315c85a802d1b7114de0d48beb17e642f4249853697e706a45f586e117e614de29b84f297e700745a84bc58b1616245094bb98afe2d4427945c1840a0fdc7db44478bc60e3402685c1012a042c0df8447178a2ee400e8efa9773178c1c685c1037e1124073810b009a025476182d1041e14dc03b45c18b82178c1c6804d01d6037c0738129167642f45dc84f7098a044a59dc01d040a395c59d80150226131c77c4bb9a17a124c7ba8077060a2ee25f5cf751f1601da5e5c50f08f52ee65c5823704cd2e2e04b809305fe099c589845296f73dd47c880768b83072c2e0481d8036044a2e0c38d009a207409c84490b821f622acc5590aca) (ReplayFast.packedGroup 6 0x1f5c40487fd030612d403b83fd15b60fc41568bf71e0a1f143b586110c0224f44038b4310eb35e450f44b58ea21b5c40484b48a47152c138887910ea021431385228b0f05f42c34ce78396206c22e4cd18db246323b3c53f0566210c3b08766998f26c439189ae9983127434a4a838a7e01a45414cb79daa26b2659d137061d328662b83f91e55323633587d503b61a9a642c36915092fd640683f717ea2c52223c68d093601da1ffc6dd0eba111c1ff8c848f73202c5a785bf07fe1d6a0bcc3f715961ee40bc833c861b0c343e345bf8b7e1ff2071c0e301191d763ae901c990b0e2c3df4c818e7e3432616c45708ba0b4c1874bf5870a311210ec5310a7608725f2c78b0f1a004a223c6dd088d0196357877500ca1e7a5d6c02f143105d604a8174974f1c442af8714972b14ec2d64b558bbe0e2c075813e966b27fc5018c0913f506961dc83b3034a10aa58dc9c116fe264a2a0cc8d0a822eca581c48b1f39150638c8c2d0a812a0e1da904302ee01da530c3152361292e14383b88e132d5439f8709021e1c3c38880131f52409c0c08dda88371e2420d880292d325a40758f75093e16b251fc49509e112a62548a4b01192486347868d042a129403b491d85660862047c08f143d1a1634288fc921f10941d948cd884a004a047c6c314450236046808e817b218c0dc4091870233ac7ba80bc811f02440478012918f3d942128458918b188451348c3934222de1148c54916b204c56d84569157293c73c8a76914b0a8c187488f8d7e2692446c5e3009a22aa084c4c5021111864118d8908c2168a166c801059a2012440c38d1605215e2c5809a8f7b0fbc2dfc6170eb516e61c288190fd116de70380eb21f23cfa2a1c747096b1a3429d8b34880b27fc4cd8cb713650d2630b8b1483d71f5c49e4033901600ca0bac0970855010e0178994806700cc02180c18c0e02aa019c3ed0ffa14fc019801902e22c5403b8e4301823d320b8c07119a1010e1f687fd0a7e00cc6ac82a918b201dc51f818103c63212019c3ed0ffa2b1c3ad875d02ee40fc10686d2803f32cc50440178e521fb200ac333065e05bc1508ea68027230c6d0801f0a8605c4778837b0d7e005400b80130086223444080331ae608a42098f6106aa2e643e887d306422bc43a788030d4e187c2db81970f12248452785c3104612d423088cd0b8e167c48e417182ea005400b801302e224744618da1003e150c35f8881006607ac402836b045241bc1aa864b0fa237343de8f1e83d716fc4008789002a005c0098171123a223444081eb179e0d2420241eb9186368400f85430d7e16fc59588010f12005c00a8013111a00cc2108a4f04520dac58381751136215c0b8891d085e22042dc86a711ce223c3e98d890b1a0d4c2608107008a327c12481eb05ed223e4618da1003e150c35f8015002e004c48e82290d4e220401987d51b9a1ef6230859e8b73247444080330f9e1f4433585b88b7f05d400a8017002605c448e88c31b42007c2a186bf110200cc3ff8deb06d608a43258a990fa216e633483531bda209a1a5c2290e9d05d600f8015002e004c021888d006635cc1a58803100a2c2c0ba87890c3e211c31589210b86174479e434b803e150c4618da10d7e005c00a8013111a00cc114841f08421d3c4234175802e0054009888d0066200c4028ac116161dac3b98789069629844238627150622920b8c8c31b42007c2a186bf002e0054009888d110200cc1b582290e9e05d43e88315063a0c8418f8a991b5a22dc3c49119118e05c44138847084203f41aa4171802e004c00a8175063a22dc18a8dad1186368400f854304521afc3e886a7153212d425e88cd1242171c0b88fcf22d105d64618da1003e150c35f82290e9e0dac0ba8017002a004c446888100661f548378ebb06a619ac334841f083222dc2dc8847104e03e42df88c7223236b23a7cb2b0f0e153c35445bf9242007c2a188c31b42005c009801520de106445b840904520dac1a980f9015e231c19885cb077a45a41da81770b7d16e675d8e5d1b2e211a235c7d106320c6c4138b95108e1e2435241759186368400f85430d7e1f3c2dc817508d62e9a2dcc7d3003e150c4618da101721ef20bac8c31b42007c2a185b906961f4c00b80150026223444080330e9e200459588050ed61e24204836b1d76334c42388b7104e05d40b8826b03be36b23a7c8c31b42007c2a1864b8fa61f3c35f8a990ffe41ba2dcc01f0a86230c6d084b78d7e2ae210ec7471ba10126114836b0d7e1a943e88353069e065433486a91bd617a408081031bca20840248de082e72f941f7403d8be614943f6401f807a3bc4209801e80db164431085ed0b7211a4283401f802a005c0098803219600f4778806d1dfa005c00a8013212600f4778806d1dfa2ddc6d68173069604c401e8ef100da3bf446188d710061e24402861f1616005400b80130086223444080331ae61f6463085af003e170c44788cd0b8a189c48e87ed0fe20a8445a4173958200f42098ef080db230c6d0803d1de2005c00a8013111a22040198367082601b45308ad51b5a0c546c08aa102e61e1c34c869d0d42180444786fb005e3aec78f85991a0105ce7788017002a004c5f8817280db22e4778403d802a005c009821d124212dc8b485c5123a007c46688c3007a2984185806d0022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1920afc6b7095103963618e26811b0394046415582aa02320adc15b0119037606e808c81bf037c04640f382be0232056c0ad0119006e00d80f282c7006c0b140198032058a089c0190225161e4db8c9f1405149e3a3863f147621148248a2714221cfc51c86b70e32161c2938d570f3d236e2bc84c709e1161e3a3873f0c7e28ec46d89f3209235c40b2871914721adc5138983129624346ab90291b92161c3d049078b160f0a46dc7470e7e236c81445278b16149c2cf48db8e8e10245418baa8fcf22e44f347e5a366284231fc7d70e7e1d1c8248bff1472289c76a8a1c8b0f105c17443c7807e266a0bdc0c71d29041608287470c0e1c643f689cd232626da082c58702f6041442284090c7e181c6b8873f10321f5c0e483c70e961d2439f8f6519161164694830f1d360b3c29787168b0f041442284090c7e41243a58d710e921d1c39f85871eca32cc63e87e48b0f102440c8b3b039230b43f287e7061e025c2c3861f21a105ee39f81051e46102431f87490e8e1c6401f8391103205ec1728e6c820b18fc36e86ff0dba2114204863f0c0e1cfc3eb8105078f438c87f83c720422e044dc41059ae21d247b28c8b076a34a40aa8104908b184c6b8480d86ba2ca23eecd7510050b8e14282e28ddf16ec5bc8101131d1ba6666898d06d22692303c6070c7f412439f87d70c7e2bdc53586878c42104c4f3463f95ae164a303c60722ae1d2474b8d710e7e0e146438b9f103203a2202d0770809181e8248d710e7e01a40c0833d070a181a074c45d01d2115a303cbf70a6a179e3eb8593975a288a29ac77321b512a635d86b9136a329c50044399cae038c19e440593a6438c67743c796da262219aca1d1bae2842189c589157d0c062ee8f3a85a3173429a427d8d7e26ca0e7c7d30b41041624b808c81d30b4c7bd40e186d601247a38e53020a1f3c3e88e5d02a220e4423408787ae21143f7403f810e02ac5118a0d007e27fc42b8d76810f03844e4808713de03a45118b770c0e28e2074cda1010f1bfc3eb8a19039e03a401f89ff04fa288c086868714561d7c321808684fb1f5c50c80e113920c542ef803f0b221f5432f8a2b04ef1b7c132c05304bb1f5c1c8825c839f0e442ef803f13fe20343eb86190fd228645188fff0d5a29d2074c5df1a3e177c2d680e9039d09760e58a9304ee10e20e7c0e1039e097401f8f23136627248ac8d710d2a07a4558425d936600fc4ff8a2b0fae16a450c41cf81c227242ef894d04ba28ac3eb8265039e28e2132ca190c0e2f64511425d8dbe47047c1868c839f03844e481cf20e903862ef80eb0b5a00fc0cf80e101d60e2c76e8e5b1492083c0468499049b060c03b40e18bbe006400d80e104fa084c29d84a8833f03ac1c5805316ba067c3eb88db094a396c786833e833f2d541c585df1802067c0708f8f0225073e2ef803f0722093437f86ef039e03a40e28143030609743ee845c849b28ac32f803f13fe1acc40687d70c3244c450c41cf807e1bbc1c885df039e03ac5ca8b7a839f27243eb8a191456197c01f89ff0d66073c5228d950ed61644511824d0c0a3d4c31f8b691f0a0c4c2fc808d1eca03c2043c10d010e359a126c01b060203820e7d03b147100fe6bc803f144602ac304839116d628ac48389c90cbe166c2f384d3022a25ec4a18905062a1f545db89b3080a1ba43eb880d143228e465285930b2a38fc5f681cf1cf220ea0e7c04d139204544a1890510a2209c06d81cf066a0994168914d078e09348da4bed83d207cc77b8827060a414441d4bb7862a197c1ae86b517d9241e1c88f5301d60fcc19e403f9af20e4401f8315120e32d43eb8a2b176e2862483cd79101a28e45fa8a2b0dba2dac3eb8a0d120e28625fac65f007e0c543eb8d0714310ffe5fa8f6e87eb0f8408e907d1ef6117201fc7d71432272401f86dd07fe2dac51c8907141900fe6bc83910bce1f5c50c8621139200fc4d9822914561ad47de8bf51472334c7f683e107ea17ac6d68caf19120f841dc890f02c536b671790ac9b431f5c6bdca191e9200ba6bccf490fae28640178d6d144535ce07b859c9adb17f40554d65882626ea524c38914911ef640587bc9abf26ec18a8d5e85bb0b7411a4d5f98a227b26acc9bb1b262cca5b9d09913e52db6163898a9013263c5b989968ca3054c1dd44b58c4226b20f5cc23130d05e672a89c0818307ac25a80c102f2382c4128f0520550ff67e18db082f30ff4060880902f115063288ca081832b5406083fd0dca12d42a08b6d0fae382c3108d2c96db26b44f481f1138505e61c283f702f21ff20f5c0c116da07aa6a9ca1f0b1628226a7c9ad0b1626a25b6cb6f16da03041fe86e30dca2c0c3eb8cf193ce26ac49889d496071f3c2c889f91caa26b22a0c7d707fa1b8c372854116da354c2a08b6d07fa1b9425a8ec90a822db41fe86e519e20ff437280c10976197c72989ad17b226822a0c3fd01821b8c49e90c110120ff437180c1127a1b9435684b5160624ac4fd89bd13ee269c4b189e3062a0d745ac854096070ff437184b5227603045814d2d942a33c64ea89c113ce33c44d54b6d90122db2693d1911429349604a80930f2934564f4840d13ad34464e1802f138134364d889a71fa626aa062c0c501190ff61fe8759096a1d045b24cf7a2a633621fec61507f933ae7828b4287fb) (ReplayFast.packedGroup 6 0xb643eb8cf709760b3462f42658fd6064416c8265070a13340558bf30b1638741e0426599d61fac0c882d9199609941ba851f099d09963f5819105b209946654375998e1fac0c882d9102e13346658cd506ea3c2c11e42cd8fd6064416c82cd01562fcc3108d52859b1fac665819105b2387440b85d711c6331c5db8da08573206c185846e8323332c40d8e1d0e320ae46638f5d075e08f42c28191183634ba0c8cccb05720ebc11e85851eba1fac70e8465198e0b3466a881b0fb61c6479f84cd079e153448988010322227a489c7db0e3206643138803113f2fcc3b580110f851bee3958bbb158238dc5da454d9c3a417c59b8dbb199a359c7cf8a28879f3cfc26687eb02ca01dc0698e950bfe2fca1d7cf5d0fd6067c66382cd19aa1f6c26980450de20ebc1728dc6875f3874665881b0e32306c3e242b99996206c38c830b079e070c0e482b908de0ebc11e446f8b0a3cb21d7c40919960c2c166871909a601444018ac10ed63fbc2c1857d00ee004c5898423113e0eba15cc3cf0392070c6658e1d166e36ec23785830b0a15f403b8c3300260a3c67584e30572417c232854d14521fc41ec8c7d1acd15363918bbb15822ed44b98a4c88df332c18587eb10361f6c6dd87191fde1f343b5801110022fcc312862710061fc41de8455070233ac20f83d919990f3e665830b1036303c2048ccb0fd60b3466a881b0fb6387459b871910062c2c3b58fc31d7a1c8c008897717e61fc437d83bd105633aa166cccb1036072c16684cd08de0f3c79f83090a9a2344831454d8fb6332c38c86f10fe21f146b783bd05c21162237c7191996206c30f82cd099a1f6c23788010ed61534440cd2f1e7d15362ec881b0b0616142be86f100a61f14184830300ee004c0d58c7888df332c40d81cb0c3e2f8c44042cd9226187c3f58ba317e606462c58dbb100220141668d330bda06442a6846f19992e8e30f8ccb10361f6c38c80110c6618c4009830317ce1f12489c1cb022a332c40d87db0e320f3c48980111b9e01d41848d6f0f8a2e8c3b58a5b1b99373e08a8c61122708f43f58e1d166e2fcc3f8858b1d2a1f542cf816f01660ca424580d9145225cc42889129b4336846754265a2a6179405a82649b1b0bd421a46f7884a05741da446f80aa1fc40b485f10bde11bc2a686f70a0e24fc6c64dcd93b61c8c4ec4dbb8e6e1ca45144dad838205026b7c7c518da1e526a9c7d719ed205e70e88170156354c6b780c30fa935be40b80ab1aa635bc66a8ccb0fae0e1467b88eb184608f26d0c7d7070a33dc4758e550479205e6b78ccb0bae238c0278cc719aa205c38c87d719ee0b5411e86e30b0a320c07a85630f8535be3ed87eb05b236840558bf3099a332c6d69153047a215c6b74dad9452445c5604da199962b947e34d7986123cfa6bbc3831eea039c73a84568cdf0c7c3374ccd999a28a439c91b8999b1cac39191b6833f067c6638ccd06d60b626b3c7230e7225dc53c4d298c563a8a67bca170e462852666ccf7199a3fd48a980530bef179412e44cd94161c8c504423d93fa1c8c4fd419f936e067c1ae89cc833f26dc67b8ccd1fea0dac16c9153033e133450887d7140617dc11e91a699ef33dc4db836313e533de6638cf706c627aa67bccc70e460d8c4f64ceba3522712666cccd198e0da466ac9990e46265a666c9b706d2267a659c81b1eea115c22a81c916fb0c2403b446596561e1c23244e189161b243e7868316fa07e40fd81f31a8220c45c285290b4e138406a8046994f00840dc4c7d86c20c5475d4bf58f0e2b325f6c627082e2012491c1cb1036220228eca850fa22a6213bc51d04ee02ac4eb87d71daa275213bc2770a3a02ac4eb89dd17ea33dc3eb851d0156275c5fa901a84ef09dc28e80ab13ae1f5c4ea8bf7005d09de4918bed0dfe179413b4bed93a21f5c4ea84bb0a3a274c05589d70b162e5c4c5451d97da268c28e89dd0d7608a44918b6b13a21f5c4ea8773218d147663e89b912462fb44d187d716d627544e8819f0976262c28e83691e8d31f649186d717da268c1148c7d0fae2754644898b05aa2dac4e84c898bbe38f263ec9cf17ee36025f6cbed18fa0e244dc8393071e262c56489ce98fb31f440a8c7d13ba206429a4c7d92461b7c5aec5d70fd12b962eb88e322a60992491c7d713aa2b9449185d7102a2d7437288e3016a1fa44e7898b07122b244dc4b5d93462d744ec87d713aa197c72a89d096bb2b9449185d70fae275463e8bf7005e2d7263ec8150dc61fa41ac822922a616e428e8b0513712b967f689e10c22248e05589d713b2274c472895b1246329c64480c118fa27844e787ed11ae398439b8a771b92336486d862715c932264ee8fed0ee627844058c8921b5329e2c58cea991320947af4c7d8fae0e144ea88eb10ae274234fc7d10d3e0d4a4a5c1f3129638ea62dc6670a5930062a982c1188102062c585ef0bda314c0a680810a0d2fd63108bed8fae27525ecc30b0b0a1b9c3e68b658e821d443ac8b64975b084462b4b9f8d9233525bdc0c701892db68898bc896d3235c00b8b8522be1cbc4014b5d8bfa275a53cce79229629e25aac41718b52ca63bd8b09882a200a255c4ab1d29292618d80cf0665252e3e787d3122921166b889208edb1db40de44d589aa167a37dc3610df512a66b48b0887ff03041ff40658cbe)) (q (ReplayFast.packedGroup 6 0x128427d4479993228121fac1050dba1a3c3468215041a11e42508077092e05d41fa8e9702aa0ed21fac05d07e911e60558cbd22110fd613b904717ee2be43ee43f18d1e1a3449a84a1092e04da02ec6dd1016313402e42f1a1fa1d1c4a0868d197a128424b8097114204da163c0eb081d038e0718bcc855b1a5424e808c8553070c463424d870a321c1f083f5195e2f341dc890f039645b42fe8dae83db0e440e5845b08ae3e8c156824c826f1c4438a855f0a350176099805d026e0fbc5a78a6c839b18844f441379ada04cc3eb813702e33d242c941378ee604dc57b8802826f04dc2b4817113e626dc17886bb0f4505c609987d700ba04dc2bc857f02e2356469e8db919e21a3474b84ed197a3a0460341718fae34f48bb405d826601747038719026e15fc0b881cd235e45f452b8b72839b29b40b983f10ec60aa460f904082e304cc082812f1ab21ef4163827680bb01a402781370af215fc2f08133072a1f5c02e84f709a211e40b891c1020a16fc7ed4171803a01a438c8171123a01dc1a082a91d5a18443af8939188e09dc8238ecf16e50176034857f03da07343c78607069212b402e90f083db01a400e8497092a05c448e8ead068107360e686110f722d420e6c5790afe07345b581050156462c30e41cd8ebe43c482b851b127104de2f08b37026600fc70381cd026e46bc0f6863f22fa2dcc52c8413101a26ba0f6c12f0ebd04de2f087e91c0e1f5c09981cd06b201a462b86010c2e2c542df82a91ffe307c0f681a5012e024c227863d026e19720f6c2771a5a0a8c6778229096907362f087e90266139c32e81ed09f2113c3eb855b0ac607343ca803e94db43d413b44e78266139a3cac70f09d9113e2f087d71d8504ce37188150b0a2bf409980750a7a46b2099cafd026617843718815167e161406087d701562cec30e8071038e46b432e844f0e7e1eb47c385590f29113e03891ad095a3964227801d19ba025c638817514d9113e30f863d0126113c7c3876b05452d7603a853f23592bf678388150b0a178437187e9167e394409b865d0ac2187c09987d7015618f404981ad034e3e1c3b5879505462bf43a18e6685472fdc4034133967e178437188150fd2161415185ad02663942151c8150dc61f5c59f85e10fd2161424a849f16ba320c09b85fd1e7e197415187ad812e024c31e42a39f0e156428d8b610f2a1eb4151871496bb392c04b85631f0d2cfe2c288150dc6178459bc04f0fae073257ec585102a2cfc53687cc94a7270440bc8171385293659989e4825f293401f86dd17061bfc0974a4d9ffe1b7437f91271005291e0488a3f80ea3cfa07fc0ff01f6294a489c3b904ed22ae4488490913f037c062489593fe288c61a8a1882e7202c0b9484181c603123fbc3d71be6348a384c3f701d20cea2a8c4151a9915365f68c410e5e3672207c33f042a2bf419e42e793421fdc4e582e7139a35943fa8d9320de382c78242e793421fdc4e586bf045226244dd919d12ae238448f893113720b9c4e18d650fea35643a7879d1e66235c76683550ed603f4455870913890b9e4dd822912ae238417389c1020216442de854d081d0b9e4dd82e70c3e2bc2173c9cb108203f407c80f713761afc114895711c2247c6b288d7069e1f4418f86a7153212c42a885c305ce17144df42e79d9a3a54241811705cd21061148d6506a9205e6b2802e8fef26841148989137646743eb8d65195a27023facd65100513b6820841309da449a3c1c2e120f505e64de81791341188e0e1801280832704020919e8bb7282c4fa86b90fed17261ae8369131116ee4ca80d5140d0f3e1148c48847b20545ae410d821a44541e787eb07820b642dd823d19aa03ac1c588d1067916ee08691150fd60f0416c80ab17e6104c3eb802f19ed08f63f583c105b2332c40a87eb07820b646658191047a045408687190fae1b8c2c285e10f9a1fa412dc25b039915362c8862301fe16ea1e7cb7719d50f0608691150fb6064411e8e1d19961fac1e086ad00221b9c2328bf3198e2fb446b854c8783064411e8ccb0b0a043488a8e1d0e321fac1e08cc7033e3d742e484650a9a105c0108803086a1dac3fa43c18782043488a879d1c3a2cdc6dd83cf0d6228a44b98fc30e562b045dd8bf1082e17245c28ccd1c6e21042a590651621172608688d722290f3e11c8e1d08ca0f3c08691150f3a2cdc6dd8ccb0f2e368c46b8c3714ee333443e84cd804236321e7c10d222d0f060868367222909962628a3e83231fac132810d222a064420b8803100a3f0c3138bf30bfa2a1c2664191821a44543f5819105b21e7426984e31c3a2fd46dd88d719990ebe35382cb0d450dd620b91c684cb043488a87eb03220b6426984e306ce1f4c70e8dbb222e2fd45c78ebb1d06235c61b91b88323354c3f581911ada2fca0c8c4bb1c3a06447298cc68323164425d8ccb016a2e5c66a410d86ea08f43f5819105b209941d785c919ee177c0288cd5021a33ac66582d5112a331c10f8ae2875f1fac0c882d91aa61fac0c882d91996238c6638375047a387472a4375821a33ac3f5819105b2099466591530bb61f5c66a88e319ee331c0cf8a96821b09943f5819105b2332c1c2810d047a176c3c1410d99961fac0c882d904ca1f5c67b82cd0e322de41ba859119aa2fcc64485df021a291a1bac7eb0322) (q (ReplayFast.packedGroup 6 0xe4008803b9a9e168201cc4970d1a14cc6b889b114ca2ff201bc2ff07ee23444db40358bba25a2016c02d12661f5c4a3803505e2250a01ac037122e0db401a835b127600e401d8123162224fa091c73f15da048c48f435b807200ec62a4037807200ec01b836106ce0dac48f892712360bfc03d893b09c62c6201bc037006b00d448d4037807600e462a893b006e0d5458284130726247a01ac6bf06b600e401a803b04920bc45888b190d520b944a1893f12761dac39f87c50f921b64495856909bd048e1bc8039006a00dc01d8c5512760bc45888123128624fc06a86db0e7e24bc591892b1ba61af426e439380f6249a1adc39306b60bc44a343938726206c4a1439386b6251c4938039006e104c554435b805a366a12dc7e904b61f2a10ec8150c7e46043e1857d197a1c3a016c21d006e00ec2fe802d125d0bc601c803b0d6e43ea10ec9370b2238620c8c31f1f4d049e231889110da1244391850681c70a1c13f815b02a6143c03b40ab81260692050c0a10e82204455b80c1145a2b1c2a18adb0db60872050c74110221ff406083e713be1e5c5ab80a110221864507858b0e822adc67d89ca81471b9c75e40a194460304512409f918a2872011c0550046379c0254055813e25bc02a8d6d12fd027e04f896b00aa25fc31080a10bae17844b38bd112c5028602a897f01c602844a980ab12ce028c4bd88e3047a257c1c4812681c701544bf80a112a61ab437280e2815702ac04f896b00aa25fc5c0802f12ae104c2dc895e8157027c4b5805512fe02844a9894f032202ac4b78621016a2c1c4bd419180aa25fc17880a3102a25ea093c19112ad028e051898300aa25fc604812712e10bc602a897f0bbe02844a983930fd23c9435680e28323028c4c183d106b6451a051c0a300aa25fc060897b12e21abc093c6b912e62dac4b140a380aa25fc055896f018225ec04f8ed512d5027e02a8e38813b30fc3f740798616049a02ac05512b62d3c20c8f3700aa256c03c896316a225ec050895314b61dac3c9407b8db644ba03cc4190d7a2d3c52d8cef0d42228202ac07b00aa258c2048079013e257a02ac40900f2257c211842500261f6c3ec807912be02844a9809d01461af45a8897b0616137c56084b112ee2f9431a857d1fde159c02a88430e163d947234127871a3bd203dc191169e3cdc03d809f8142254c4018ad70ed61e4c4bd407d982e1c3a03dc963169e02844a9809d014601e44af807b129e248c4bd88b10d9e38944ab84df062a294203dcb4f0142254c04e809f0146049c06386bd1006137c350834f062a255c1f08f9680f32d3c6d140598dc23cea02bc15500ed0156039807d00f601e402c805500ae35c43a68743236e260c33a897a8323104c4af8b4f0142254c03e807b00f2016402a805707de260c0c883bd07c21fbc4ab8719062a0cbc0f482f1236e1cb433d867d12f60ae46de42f18142254c34786950d5a1b8417841918826257c1f78983076a0ecc0a28191103625ec541817716a506461da81450766104c4af83ef130602844a98a8302ee1fb45a9897b06160ae422c8963101619540c886db0f992d4e33a8b8312e625dc13f8f3f18c201dc4b3896f0a7634cc34687ff0d5a38921f7c81315060fba5a8c6b712e119d63618674969f02844a9836106da0d9c4ab894f12be22c4185881b12461ee429fc4091eea160c29f8c1d100522c64bd87730142254c17f89630d9e3892166c81b0616200c4008409116232cc22a81c3077a2f943f782cd167f1b6c5904b379dba2bf61078f3e94db187c45d40e392e225ea050c0e312fe1afc050809d06d6371a071c0e312f61aec4b8447381aa2d4a071ca6d12be038c4ab847322a61f5c4a7835d152e25aa071ca6d12be038c239c9630d8211ca071c6e301c511ce3eb847294db0d8c2098da2928342bc10b475d87ee456a33ac0a1014619d2178c47d1b7904d687e81350eba1d1c346894105e231642974939854e315a450c09d0146137a43ace7305e5203680a87689017070c32a8be51fdd1ee61c18ce68f4b0e0408e4795860a01da3c7c68d0d1e1294108861300ed1dc63aa8f3e8ec71b6c75e46fb83d21b5c36ec6131549172619385c906be261a33ac72d0f49075e33a81d68d0f0c0c40d81cb19ce116c0348f888c0f01d4038861c8b7f11c42d2459d84520d522c9c7d3081241ba2a4c4c10a92153c2f643238cca0c8a2bcc77101c9157e416883b10c2209c231847089ef05b40b7812689db007409b448f8e521bea128c2b102fe01da0e6c9e7039a09421ffc4f710010fd643a8d2682e304bc1fa8b070fae02ac0b843f580ba42d40978b7301560fd44a1890512f626cc5158a2314721ad46db865f0c4e189485c8e8f091d0fd602e80ab0fae36e443a86211812289a097c05d070a1f5c40c80ab07fe09346dc827719a604a643a86210252289a02ec6dd07ea0174071c5e10b710176055805d01c604bc3eb84ed1f5e24f418a8e310abe314450b455f862a04042ce8c5114410fc61e38a0d17022862071c0ab07ea0fc436e83851cae0414347868d042a128424b8f7501c601da1f8c6dd07e113b65138a39143a2f4c51a43f587ea1b7405584ed07e318fc1f844ed9ffe13b21fac0ab0fae0fd2276c4ed09a33d2440143f587ea3ffc26884f79006139e3438af689a30fd48a144ad8afe) (ReplayFast.packedGroup 6 0x238c5db89aa86a704041b4822906a60d5418f83210842107c41d85bc871f09342eb8d6d0fae27a44e18ae511c617245f58885135909765c889cc849b35b43eb824d04ba18440948a6a84bb09346b687d704ba1b7c3c7863f1ffe0ffa12ec24d1ada1f5c1c7825d14310e3e1268d6d0fae0e3c12e803e871f2dac7918d6d0fae24dc4a188a084bb1dcc1ff424d8c2209741ac87e1070a0e3c1c8824d0fae35b45b589370eca1dcc50c83c705aa27fa3b2c7d71ada2dac49b82291e4620044a189f7132640844e08045062a0d3c2048ed10d261a3c252863f20861d92126c25d071e184412689af136630244db4895981226ba12ec89504ba09363eb8d6d0c2204a411c88190bae253c8888cd304ee2edc126917c929f18443eb8d6d0252200212ec895047220642eb8b6b00a609745b582390fd21ab46b687d7045222844a188f5142628644fb89930c4e1dcc1b48bdf0d4a32ac3e8834f083e15544a3c0f90d3d250e581893f8c423d8c49dcb97132922865b587d710021dcc4828a19078e3eec45048959ada1f5c44a8937936632dc4d548958bae20643f48d6d0c221f5c36f8895025304a46dc48958bae206470887d71ada20043b98894832304041b48354805b00b40c8405580aa372a2afc02d00aa157a270c02d00aa138207fc02d00aa03fa247c055091d240e01680551205153601680550a9924ce02a802d180124be02a802d14f10386016805501c112ae0168055095524ae016805516d1148e01680550a45118601684608aab00b402a855488d70154016846a924f00b402a8e628aeb01542ba401580aa00520fec05503f90a9602a802d0549247e02a8f18801700b4005491d80aa32fa48dc0551a710ba6016805505d1245e02a8ea085ef00b417b47fb805a1fea426c055005a213246ec02d00aa457a46dc055005a41622fac055005a17d2397c02d00aa1cba462c02d00aa354245ec055005a37da45bc0551eb522c602a8f58914b00b469d48a180aa00b473246cd805a1b32448c02d00aa29a2423c02d14e120fe02a8e2c907b01546ff483b80aa3792417c0551c6d20b60168d88905300b46a04827805a362a254c055005a12a2411c02d00aa35fa410c055005a3422241c02d00aa120a3edc02d00aa34023dfc02d10511eae01688228e9b00b44134723805a208238bc02d00aa293a384c02d00aa211a380c055005a310237bc02d00aa20ba376c02d00aa20f2042c02d00aa021233ec055105919d602a883e80cf0154033465180aa20ea327c05514ed190e02a8b848c33015454a45df80ea34fa2a9c9af181226ca299c10d0fd913d627e83ba88a71c5438b88431b3219445f240898d1a129424e80890d1e205479f813785620aac62383b3084635ba044c7d7011204da0cfc19f17c90d6e0878f3e85af1b5c3b08920854702d48a9813285271b0452242819e0a2fdc13b8a85182626820bec8150dae0e540cf87d702fa156431e828082fb19540be8b5d1d7e01da140c8150dae0e540cf87e90182156432e80130f560b6c346868f0502181c7778b62850307a41ac87d71e7e0ac46238c1f1e0a09dc0d5c1ab037f2a144db41ab86b22acc529419f8bca014c12e88150fae03043b580951a4a07040df819f0fc206ac32e87ab01120a04640868d126a32f438a40898bfa0222140c0c122021f5c83f8643137a280c5bb89e283571f642f2805304ba070430f81ad0356069c09d864d0545067e0e088150bca05040cf87e8837f070440a85e50716381c0a0819f8f6206ac32e415787c2243a095c2d71a6a26ba074cc0d145e28443238b4b0d0500e62f184f4806f015401684bb01c100ae18e89de80230e0c1ad812303960bfc3ed802b002217fc7ba819f0502055c19e833b0256193c074402b87060d6c0918039039600ac2e982ff0fb600dc1f08607033e1bb487881bf1d020c3c2298409084a200c009876b2122236a0dfc7db0a65048e2e98122806f0d6c0158039006e3dd41c1860709b900de01b835b007215fc85387db0ba616bc17f81150a761fc41de819f0dda45ec149413d837e042c09e4533a0763f7226ec7bf00ed0a061ad85d30b5e00dc17f8383022a1f6c25884c50022124c72b82930dee0a02249c0df1b1e04f2149c055005a0a4c18e8a5b19a6106405c8ebb0aa60014680429393b222dc4d140b980aa00b418e8a5b19a610646878e831d76154c6808085017202dc43c87d508520eac149870085030f8426284c70026108c6a383b3050203ca1e0c0df06790b3e16788a4872701543f88dfb1d41012602a802d0091082602a8afb04110a2600e828886b71f6c3ec42f1943a2ecc50842099d1a3d6a01bc36b006d067e1c1833b067a085410680df1bde124c262853108f5057e22e82af1859048e2c28f2f0d0e00ee31a8637002500e60e582ff0706204c6508708806f0bfc01a8383006e048c01c89b7168e0cec063820914fe0bfc01d4039824600e401a82ff135e0454358865f02be11940168055135e30244d988dd0fe21fb41508719078222f46c2818513460f2c53c415f80aa00b44d488dd135a30242554123806e0e0c19e80df018e0bfc01c89af006e00d41c1833b03d232bc48e803b14de26c44c089b316ae26dc0cf87ec807700ec4d4403985fe00dc01a89a907061f6c19d833d041a085406380e701be37bc66889b302be)))) (q (q (ReplayFast.packedGroup 6 0x26ac4db8b81130e0e448a98cb5112a0fc204fc03f0fae027c4e088571379027e01f80330fae027c4d580b50dbe1bfc6a18992816b133c6dc409f8066215c4d38b81131e1bfc05a86df166900fe01987d71ada022449e803f026e014c0b9809f0dde027c0bc8089006600fc09b805302e604cc6b687d7142627dc4c989ab06d201143608229028a342c768817c828b00cc3eb8d6d011224f42f78807028a102420c8a5d04ed027e0bc8089006600fc09b805302e604cc6b687d7127a027c49f805302e6068a0bec7d71ada022449e8c8102f9068e3eb8033070a02240d1876b037e342a0e3c24704920a5c17b41bf8fae27dc3f687f10e320ef43878ca90a5e460450a41a3806602243f8880314b60ef42048277179a45b452e4179811200cc01f813700a605cc09983271ada10bc3eb893d1e4624dc0bc809f128623d450c89930ee60bb452d873b072505e63eb91630fae35b409b8089006600fc0298173127a1bba0b9c5f7006505c62f785ed19a615d209bd15702660224019803f1ada1f5c09b88e31b722cd40948bd0826f455c0448033007e35b43eb893d0fbe179402881371b7204a43774137870a20641858ae304d207848a6823718660b7c29c4133811200cc01f8d6d0fae24f4021915700d628245b382768087022401987d71ada24f402985f7008500fe1c2851f11d605c2019c0891ada00cc4f287d708f22bc2019c03f011235b43eb81370826139c5fb89e70266104c49e803302e6357a099c13313762e044c682a314d504ce01f808902662dcc8ab81708267178440a86e302660e243f44137807e17846b687d710061dac3b985e7102a1b8c2c282a304b501063918642807f00fc3eb804102f208a409b89f713c6263c209819082f31f5c6b6838e826f1f5c0448d6d127a00fc021813713ce104c56b8a1902f205f65438a1482f31f5c6b689e708261b5c401876b043a342a09bcc23131a325c4ca40439322281461189f4808300fc3eb8d6d011201040e684131ada010c04487d71ada24f464b8c2313f1026e2458aaf0cfe0a7c0fe4041807e1f5c6b68089140a264c4f389f7013628548ab90690f7a010413b409b940a24f4543403f813602d401f8d6d0fae068c05a8ad7007d026e2f280890fae026c1c5817d102a1fa46b687d7026e104c27389e713c62f444f241378fae35b4060813702f2279c01789e882f31f5c6b681790dae1ab440187890f0e06fc47a8a13140a285432f8db721722fb438b88d70c9d06fe3eb8d6d02f21b5c0178a1f0b5227e20d5c7010c8505f601f8f230ee622e44f389a517d2278a04dcd6d0fae026c01f8d59062a068c0be8d131349068e2098af7033f3b544f3417d83e205e64d5802f1359026e3eb8d6d0112030404d81792202344418a893d168505e620989e713d626942d489e2826f28747d8802f144d026e40a80c100a6179404486d70fd20d6404d8aa3154a32043478719026e2fdc3f68f05037d04de0e385e5026e060409d4137803a1f5c40e809317f6068a089cc1304ed026e2f288150dae1fa41ac80c1011224d404d87190ea6044c1288c69183e0ee47828919037d026e36b881501121a3404d82ab235a085c2c1801d094d044e49a81e90bca205436b87e906b203040298d6d0fae1d843aa81c7042e04ec08981a304ee3c145fb81aa8137205436b8b21126a17943f483590182022434687c5094e067c00e8217056204dc60f8f05050206fa044cd6d0bae093440a809b16d61b5c122808902f202d43b88f3f0d1e0aac0be87c482f30224122824d01361b5c40a85d7072a1dc43c74089848a026c5b5824d0bae35b43eb8ae511c602244e08989137a2c0c61140898fae026c122824d15ca175c471808902f21b5c11e83591f5905e64d589a112ca261a044c5d7049a238c20c82770112091404d8b6b0fae07ac4e3866702f107ae2eb824d11c62b9404d86d7047a0d645b587d703d627dc4c78a97134d07ae2eb824d11c6106413b808915ca026c36b823d06b22dac6b687d7020a264c4d5804504521b0437d8246820b2c0c25d81eb05aa394c333899881130914126809b0dae35b410e8105190224d404442458136093430982d68137093412e83ff102a16dc6b685d7079e16e41c286ad0dc612d411485c9179a0cec0f48caf0136263c1b4824505ca115422e8409034233bc6d789128137093412e83ff079e0e142e4833b03d212d411485d70b721b8c35688150b6e1f5c04d8993008a0da412345c98c1e3dd204dcd6d1606308c04d8994896b093412e85d707fe0f3c2dc86e31ada1f5c4d584b5134e2c0c5bc43ff8dca0e2411e43cf9ada1f5c1e7838f934a0e3c4d543cf849a04cc40a825d0b6e1f5c1e78a150b92265a1e7c24d026635b41e785a913c6325c4fc43cf849a205412e85b70dd21f5c4f387f9221e1dac1ad83cf04ed09766b6824d0182175c3eb825d016a2b94880907f102e35b45db89a5071f12d4578425d9e7e09342eb83ff04ba10bc4718309071e013c2c8844f0c7e1d964de8c23131118fe31f898f132e16a44c3463f862a2d0c4d785c985aa27ea227c6e30b0a320c63a8563089d09762eb824d07fe097432f903d13d62b244cb425d849a35b43eb825d071e1ddc4dd425d8182104c12e802f13850976209825d005e2faa12ec41316ee09721ffc0c10fae28544e0907f0fae) (q (ReplayFast.packedGroup 6 0xcc512835902d6077c50382bb13d20d344d6837f132a1764006434d82d6077c5038033144a0db41a6437b8c1e130a15dc033144a0dec1be82ba869b2cdc4ca42bb932a2cdc4d641df82d600cc512836706da0dac4f48995135a072c0ef8a2304063dd42c182ba83bf077c6a289d6859b2b74380883c857726b4185881b02d60d64608823b8ed60b320efc16b0066289415d81df143e31ac1b389e883bf00cc51281df02d60aec0198a2506ce08ec4f481cb07c227e4101848b2152288a15dc033144a0dac4d6423b806628941b3836d13d20bfc4ca41df86da26520c3c65f08ca24ba0b5c033144a0d844e1414f9826275a08bc30b19cd02f61938b77042e27a4185881b0966231c6368012815f05bc48b400f88160efc0198a2506e610cc18b833102d6003c68b843117122e1c47c83a517ae074c0c380b105762ad40a7885f10c221bc33e86ed03fe15ac2bc400f877e0c5c1ce8033144a0dcc40f840b03be10445c3833118922ebc5c48431001e08ec05781170179077e0ef8033144a0dcc4eb8317077e0cc42178d150c5610c42198bd702d61b340588da483bf346c4eb40bd820e0bd44398858810f0c540438033144a0c547418c7d13d2329447c846f045a208c4f4846f017a23e40198a2503be26b418a8e83194a1e1c232805f16161f3c2048b7f132a248c5118dfb123a1e8a05ec22d043e23e40198a2503be26b463e831513d232942cd86b70d7a1a6434b8a2313f2200c3ea8079069a20a42dd8995017a0482237c8f9006628940ef89ad062a3a0c63e8ca5160a09d459587870e9e153c7d086b70d7a2c4450f8a2313f2206c510830b0e7e11ba13ac7010dda190c42c8b6d0fda35f42958c3d020d077e18a8e8318fa329460986bf025e08a455c874f0e2e213c13a8d7d03be120a276c4ed16ee270a277c52b0b3d13b60198a25085e39e43f68dfb143e1c642958a230b3e2bb43e989ad15ee41ba273c76b0f223cfa1eec67d00aa22243f683dc899f06645e744c9957e2db40d544b59d522842257c6bd14e91206240867e839b370c5074001800e00040e644a78a56015223ccabb11491046208818b086506862be8583103630cc7ba882b034207245898bb8872326541bc85bb140e16144fc8391062a27e45038ba117c2287c0f48aea87231c643a0875114420e4450f444f91ba190c32788031266219452a43ff84522aa21fac37f1ac50fc660988bd13850f3e4ca89d706da2ec420c831d1cfe240a1e3c3151c3d0eee042888287632eb487e43a1871a31ca1cad00718ad0e4e185906284433ba411080b88723122c5cf438f8d6230dc4778aac8717206c36d830b095e3af21c4d0cf22650e165f68dc90e010d764e380d513310d46057835085bb004c2be8635189d006e00d8d8e846708cc11a82dd05be33b2187c029004a1692180c50708e107360e6849085db26f406a898e85af11f45d242d58162059c0a642cf90ba1c5a159c3cb104109be38187050a02140c136826f0faa0c941d087ab100e189c38b415b82b60ed2157c48d17910aae2b88067115d0aa6427871685471c8c4354281819e035c02042698f0220ea12ecddf123d096e1b389ee849b132463d42478db20c02122c23703ca33f211ec6751105087610e8033144a0dec20b8805032e167210ecaf10f3a2132106cfef0afa160c1548012840b01d4184827f09da40420f8c7790e2d07b62c58d9483d72cf458a41e1812a024c265801d046d07360338896837f06b478a41a38e3627aa0bec3b1226905e6075901282e703ac5a44133894a04ca0b0c0331475057e07687b500ed05163808e28826f1dcc73987a082671d4c348412f83ea0f5c66b41298efa2402089c2050f4904465198361138d04161b0832e81eb1cac3948642818333cc84a89b4816b0834717409f90222d0441540899b8a1d32006d11901d62e54006405d8e9a1c22021cb7913f100fe3df8860806735b43eb8089127a00cc01f8825124a38743ea803f0182022401980430a3e04bc4128fff124a0c5406189a113921abc5ee4043806600fc49288251c3a030440c87d71ada022449e8c5707f21ff438c82b3055e45843ae90d70bb601741fa804302c2381202ec8190722072c831815e808720241fa86c5131d00fe3eb8d6d011224f401f809f0472010c02e805302e603d408886c1016903d63b289c0816b1f5c6b6803f013e017411c805302e6022402180f5016a08a449e81131326263c31f84bb020a1b5c354876b0439044e3eb8d6d127a2dfa07ac93d127e2c6a05ac239160e3fea02ec09f045208e401f8d6d006620643eb8089127a178402e811507221bfc0e59153196a0f1c356917d0ee60c5462880b509de197430387ad185a0c3c8788b3b08b63e8c29883ad11a61c5451440b5806601748a981cb0722178404f8239007e206404487d715263aac8028c6903da116c16783ba80bb010c04f8239006602246b687d7009e02d402e81291b722f540f340b58bc22064371858511d6320c22780f50ac2113432e4043813e08e401f803310321f5c0448a05137e010c18a835d17260e448a98cb52169027e01f80330112027c50889bf135201ac089409f807e00cc3eb8d6d011224f404f8a13144e26b428f89f9097602d436f86ff127502d628f89c3143e133c60483f0813f00fc019881901121f5c04f851f1342) (ReplayFast.packedGroup 6 0x8162aa86a6811f023c006816a811f00344f48a23040a023c5134205940e288c79f8033001a27a450382050fe20ef41e889c3047614cc087827f188d08ee0388761042a2bb45f74205801a27a457c89d682d72bdc56b4167942623e45e288d7099102f656a8a26811f382c4eb800f15aa270a021c7310d6e1b1c38d8a810e061e8403282bd1ad6385a006c0bd011e289c51187ed0e6a1ccc05e8a2300662894021876b001a270c21788f90d6e2b5c40087f103320f64327864310fa107c42387010f461d3c1148874811f204c0478c5707f21ff2047c7190fda289c05e8a2300662894021876b001a270c21781670392297c3ad8a21143e023c3638bc7194630ac3d0854503320afc1dd887482cf1c643f68a27102602f4511861718ae297c53e8a210812328a05ec0bd16ca289c5ff80bd82ce289c05e89f90572161440d800d1386304c4eb823b02d63cfc18483e30fda1f3436c8205021908ee05e89f900861dac63788ba82d7281c0198a25135a0ddc2c28995009e16ec5bf85a70fa624f423e8be10b9a13ec0fc86d9143d059e05e89f9057226b42c2881b18ae0c243e686ad0db2287c32f8c1b008502f605e8033144a287c021876b1002200c0cc86c90cbe3c248a58465109902f60198a250d7a02f20a7c30b167d038e6878e7f01f2186205ec0bd01c62882092c3151d05038e33380430ed629d457f86a30972200440180e183320b2442640bd8ce2206c3cb8043001a270c21788f90dea06745f28a270386304c4eb84250fe20ef41ec83d707ba116464585210f660c2405e868e808700344e1804301c2288c0928a27029e059c0b58a210e7e304c07189d683bf161436c87c282d7010c0708a23029e059c1c589ad006612dc5124167824a289c299800d1386049451380431826275c0a7816701c70ecc64580e30e1d059e0928bff144d015e02b870e829f0ef409287f1144d049602180e114463c9c40d8395024a2b2c3dd8cc4824b206c79487c120e503860218125144e0fbc0b38a21024a289c00689c301c226b449286c7143d03860a78125144e010c30a80e082cf04944128a26829f0d641c6816a824b0494021800d11f20fc44eb8ced0fda1c6438787110fe20ef4071c3b500af0a1413f80e30026143428a8056824b288438e8043001a298c59283bd076609ac3b640e5860a315a070c81315b622d422a81c90f29010e0198a25001a270c1b0800d1386039451380431832288c2be81b1029d010e09280e50086038451141258812206c56b8a2281c300cc5128a27081200344e18803100a2c2c3bd861f062a3aec55089031992072c070865d0bb2181a021c0e5144e010c24140e581ca04941ca8a22824b1024793881303bd03962048033144a00344e18125062a06c44eb80e5077a2b6c2c18a23066210a475d8add16162a840b382cf031d03960728a2316de00344e18315102600cc5128a85135a0e4c1c841b188462332072c033144a15a40d8876f01ca249450f41b1902606c2092c8130afa15dc5118adb03bd010e021812505a600344e1857d0f821eec0098f29084a053c51341df994606c61a48a208087010c092cc191445038618a8033144a23e44ba8f3f140e3a2c6528aa11d7609d2021cfcf0085021e7058a2680870c24220843b088600344e1842f0cba150479f8a27010e281a006c3cf1446206c0198a2500861dac4018a5b0812275c1f0808b135a1afc0ef800d0fd9022e185838108a90036021876b14b6275c1f081df079e288c40184091036022c4d680e1001a070c4ca838308ad022e1c0823a801b077c00683cf1446010c3b58803083e200430f8a5b06aa206c193842f011627e42c280e1038619742e685d50fe2284c5038b6d041103865f2835281170114707842f109a022c14d82f680870f3c511881b03be0034208804301c21ee44ca816b098615a42c289f900a206844d6804509be12c43f68719041a12cc0d886570c92049407b85c317d5130e0ef83cf1446120e5ff8fee86a72ae451040e1877a3dd43f785830e323fba021c033144a077c00683cf144623e4172830b135a0d4c4fc84c30906284c045899506f624f40218f6301c1022e0198a25022a3394080816b03d2022c1f090d889870f3c511830b06a6014c181830903be003440d857d0b06004c7ba8077038635dc0b581531515120e1e78a23060600ec1a989f9061626b41728033144a1044627899504520fd2237c7370c9d0d4e1e78a23061626b418183090822206c2c283530076173432e81c903862ae403b801314421434263856686a700cc51281df001a0f3c5118011132a161418589ad103623e4509846f0f861b6450f85b506a511be5ff81de88230f3c5118033144a104418586bf1359104635683cf1446206c0198a250f9614e463a8f7513f21ee436a8051034226b21aac1df079e288c2108805032e200c3b58185001a343c1aa89d7043e11bc208801308460a147cc446f95822882208c1df079e288c2108805012e065c0068d0f13ae0f841aa88030ed6206c11489ad0616080c10681c910850f3e0198a2503be2b5c35b8773100206646048a1f11f225d46a289d718d626b4024834d84520aee3a7884c8317062c0dc41df944e20941fb88131442077c55b8c571aba0e0480689ac83bf289c56a8a2282d7275c0198a25079e0c74741400d8fd6))) (q (ReplayFast.packedGroup 6 0x3dd42c18c4e84db09dc06b82d9074e09b401583ab081517666428482881710642ff860300ee0fd4184851f150a32141ac8ce709050eae13b81610bfe3dd4162414986be120a06bc26d074e206c01582770a021c642ec84410daa106439387250a2a102c1d583a502d2052406b86428bb32494136440b8df2296a1d3c26d0eb619da136c26d098609dc1d38c1302c10e9e30083eb099a162c13b826d0986340c13b850d04da130c1df840b0056140437e83a484db176416c8ad50ced051e1d383a50292051c37c826d0c86201c31287008bb309dc38c86e90bb21bba374c2770a1a102c37445d9926214321f5c76d0eae17643ae87190ee200ac1f582151e7d0fae576853907d20fac67147718eda1c643ae85d90ee21d5a3bcc9310a3d1dc62868aed0a3e0d8c114856b069d1db62ec861102c214345bb84c28ecb15ac65145d98eba17643adc351124a05822ecca3f0bb21c643ae87650eb61a541588f3e8eb7206c3ad848306f60e4c34a84c30a3e07a468f8ab08eb716b4063815f09860c541af8a8e8bb31d6c26d85c50bb2133c2418c230b2217f23b3c54102c11d963ae875b0e321d9426d85010eda1dc43b347778812116422a81cb07311dc640d83930db60c2c3b180511ade0b7c131476d894a206c344876d06161d8c1fa8d6f05c233123b6c5010ecf46ec28f47658eba129430881611eca3dd42a0475b8eb61d7630882d88eb719243abc3510c2205823aacd07099d1d4e19e834104260e6a374c6e90a011cc61168f208e3f073428046ff8d5a1b6c37dcab90a3d0b1660984c284e30b1413846f3893a1a32378d00d0a3d18365bb850c8c17183430546ef95da147a374cca309d91b962b588028dc70c5426146df814e136a36bc5010ad62b02305c60b00ed078e1dc8d4703c518e631c863500251b563fe860b15b519ee33d8cab0ff51b165f8850c8d5f103434bcac10a011a065dd8500834727bc0d189ec8cef1404276871b0881195e00f8a0c8b0f161c4cf43518a021c74276422b8982226444e87ab04561bda183c53313990b6e333877f15990a3636d830704161f14146821106a10a3616d828c8c93184c3db463f87ea2682020c66f18a20c8402080ba8bab175402c463d904a364231dc76b00910d8e1b383630a3d14a63d085290f450be643a82f881d31bd407440bb8fa602ea02bcbf900ad18760388c7e8bd717ac31e451b8bd6187200cc5eb0031058e2f5816281e717ac28d400d81e60032302c60500191826304800c8c1b183400645f98bf200320acc159001905760ae800c8c17182c00646398c760032319c633001918c6318800c8c5f18bc00646038c060032300c601001917fe2ff800c8bfb17f400645178a2e003231ac6390019146628c800c8a23144400646158f2e064a2afc0250abd03a633880e8824b0d84092406f883e01ba303d0ab09d90ace1e482b28b0f161c0b045fb9186130a21ec43d02c10fd636d88c886cb1b541fa40cd86ca0332140c0250501049e29581268157243c0554039807213c207fc00301fd17de4098ca08b831aec2e045ef8052249a0fec02703f9002e014800a84cb171c13245ed90262f622f3c6e11ef90bee03a82fa84b7096c27641d7853e075a2f2c74b2039178626984e28bbb2b2c3b345dba10e11022ebcad30999172671581608b7b32c428a45bb948213322dcca43098516de679851e8b6b17ec00645a998c200322cec6b70d4903766c780dc806700cc7e241cd80660732088c033022115e60198756818300cc06044278066109a015c033005515de019871e862300cc1884575806624a216cc03305b113ae01984ea8ad700cc89f4569806640022b3c0332045150601990708a7300cc5f74521806634121cdc0330735147e01989b48a2b00cc484450d806627c2280c03314650e5e0198396873300cc1cc44ed806628da26dc0331401133e0198a1a899b00cc50744c38066272a241c0331339113e01987d8888700cc3794441806628b2214c0330de1064e0198a3c817717b42f981930175104628385f2880f2d9c51743f9966e44e21fbc0331ee22b844f8425d862a097467c43f1806600ac5a18a2c87df387438289b1145239dc4e3405780ae1c4206ec0dd01890f765f2810e8517167c2d080d3124d05e67c7853b02f23b747c98e971e89078e0f1828a84e30aa413843cf8d022c421cac1b11c25060e0c184068723305403b438b862e05241d34373804a009c19b427784ee277a020c50309fe01021aace8103490d4e1b98e8486a30c1c15b403190760c6c01842d38a56246a059c0b306a10016585831d017200143ed42cf8b8e36a2165c5dd1b510afe4558716857b1f3c33b429b8d3e16f213ac31b0e99087638b8d7d0f55086635286a90cd213020e7c7d10d3e06ce07c88c482d71dcc024416787c20d0419e83810431035e3978a5a813f0fdc04f400f86e62d6406b81ce801b00340b5800e819b06cc07e8120817b0654267408f8dc21a32043c0cd0b45003e511800f138602f400689e9082600cc5128367011e23e446b880315e22c2c3f883d3010e16bc62e8b6d02ce113c1658cac810f00344f48033144a023c1b3841311ae1fc41e98b0b15e223e410e84ed0c86193c26d887d0c5a01fc266400f801a27a4511800f13ae021c0068b7713d106d625d8701036a236a11dc5291c19) (q (ReplayFast.packedGroup 6 0x3b1451540c9819203e40904275863209d2162cb8905e90ad671d803084e31784240426fa11a18844f390e913a909864de80a71381097e4e086210a090956276856b19461402128cd4504ed091e1388a9e83fb0c943d541e183aa07f2078c40d13b9006613d80f101560062049c24703c2279a00ec01d1c86058c0498bfb0155091e310914283c3285c7628a1882ff0d8c89c850c829f197c3ba8acc816702cc06d41498efa1bd401c86670a2a180430884cd0b16382c1378276828f133c3108806827b338414383e51c8d04462ff85a91eea0c243a2880b08b9039612f82610dce0142060cf69011902b628887148143015c52e401b815a15e41f383590182052408b801b1e4e058426185ff1eca053a00dc0ad003615e41f380e502c2028408886670569039605680e504ee04f41f380ad02fe0524060857906b2045c4918147075a06c45d38576827b02b4261831500361d52072c0ad0589006e00d80c10af20f9c18580ad02fe05241ac80e50142058408b813d1fde160c7b28540827b1744491811706162f943c587830c6e109409e85c3189e3e8c12881e10f620982118c5190e1d039605684c3046209dc60980ad029203042bc80e502c108c605683e70af203041858359046232740b04231815a028e01c87ec803703042bc83e7061602b4261817f02920d6437386ff00f2028c12a8ef70f8e0794118914d10221bf42c0816100363d3c609840a80371b9c2f3824700ee071400d41818bc6072c22481810ba50f9e056862d02c213b437c83e7029203042bc83590ca51bae28891088ca71b842f3804d0396178c256872b00ed18b62bc80c101ca05222e9c5d3009a3c0432945f99a9609da2edc27f210606c42fc910287cf08442bc881307cd175e28b81b087cf02b410885790bae0f9c13b8d4509d9175e0bf87fd0421039679380e489ab32ac1d086690e990e8665586a50d4608bc2aa4211815a13b43b98210868b25d4400884710050846056816109b613b410886f9015a058427683450f361fb21a2c0ad09da0d142618161182609dc2bc817f01820e841798f3f0bae1d5c2c584d50d510e8605681610eb613b21a2c0ad098605846098277029215e40608359049e1d6a108c0ad098605840a4857909b613b406083590d72304c13b8239085e1fb401c872d0882093c4ba88010c4e189410842f3860a0f8c13f906c849f072c12781b10b520f8c7c5424f8a2e18742d442118fda1cd4042824e80ff21f445982f300fe020c31641f1a1ce1aa20cec7ed0e661cd4652864e83373d940ad41658ef607c2072c81301ca418a056c3610eba242c6c980ad0bb61d5c63140ad86c206744e68579042202b403b81650eba242c6c985b9074223842178dfb1a8a22dc0cd8916833b1d94088819d0af102b61b0875d1b2616e4056875f022102b61b0875d1216364c2dc83a1077a23846558d450f52200c4dc8409068a1084645859d0d521d3c384866909621d34056849b1795084606083610eba364c1d083bd02fe15e41828211056e1d94088827f0dd51d961b0875d1b2616e43afc75715fd1d7606083a1077a0d640a481170af11d5e1a288028c7b1c3c087851100ed05760ae8be500ad0e861b087f1139a05242bc83590396204c3ab857906c21fc44e683a10c791d5e4018a5b081226e41f3845687f70c4c62e8716874303040a4857906b2045c1b085791e4e1fc44e6417f87f603041b08579029205fc1d087568cb71acc33f43fb818205240bf85790eba0e861858acb10220e820a4c65b0292130a15ac4c3062a1d520bfc0c102fe0fec2bc82b5104a15a215ac2b50ebd05fe0bf80c10af20ad640982b518ad05fe1b087568037174c02686530eca050c009801b02fe2e2a3b2c10b0ca7174c32942b5860a0ad4831475d8e321c9a3adcb8302210fee2bc83fb06c224943abcbff13991cae2f1818108910fee38c8579124a1c9a1d0c3fb07411c9e3f681608e4b0f8c79f401b97b6006a37fc0790dce0c2c16f82548dfb1b9c185809704a91be660485da8d771aec35b851e8b6f12dc4d94377864e0ddc2db429b85361f52377c1b107691ba63a688ac8ac73a54300440b876609da1f5c41510990da669e84ce80e301d4038851a81df132c5968cc10b5a0854077435f97a2136a149c29309b5053e609827681af206c0a740418dbe133a01cc71901ae00e436b8041124a05841a8835f07c20da416cc5ff0c062df416c43698dfe1402124c04506d209221afc6d701ae00e4020892502c20d4440d871909860c540a385ff0c063d9403b830905b21b6c28f82290eee0d3a16cc81b18da1f340d89072828f130c40d80c106be1b6c185848318da06c449140418072180416c40398a02010401c876509d900e606b80391c160582020c0d70072058438c83e710261ff201cc50107d6035c266872b0072145407a885b0a020e742c58515008100e62058351028e147c1f585010fd61c640b286e900ee23fc2c185011036147c3e687c30606349400985630a7600e48dd84da8dd3059403a851a8cef1614617440b8a02145428686e50816235c07a440b8f0a1532136c6db10360c2c0e18b21118d051e1a8810d07d6133428087190cce14b457684c281af140406b81610e521cac01582770a2a106413681470796296c6698b0b01ea1e143138700875714040158c50874f) (ReplayFast.packedGroup 6 0xcca0c6c9a91fbe063472742738b16167c24285a1157a0f9c3ea831d045e217c45182d5082107ae30b81ea84df2c7c518425f995e0d5212ec859020d010e1df804284ab378c2d0422f8fa6323c016422b9d76240a103c58b040d089635f89a8840f168416a8d3283db22c41a34027805200940138ec111c107962de88e083b30934009415187da1ff20a4c317077e0a445c341358b163d0a094cc570ac6167c1478485050103c650280a713e900763588bb4801f003c00e856b01e22b54261831500361d0437a8611099a14344078e0b04ee0efc498851f0c0231245d78edf071608bc2b383a5025230140a5810704e621dc42c41298c42215c40384db0ed6161437387c281e3007400780998292140200ec00f003a18040788ad50e82203c7058ac7013210040ec8c5681e3003c3008ad50c2203c44f289eb03da26ea078c00f0c022b5400d86111c162fdc78290db16162fb43ce91a1069e1c2411686a10d3a1a6423c8f1e8133203c49c8348803b180404c8611003a27944f68151139d00760078207026a1d440788601013216bc308801d025107763b581df216d04a609486db21b61a3c6138d2b1e6504a65fb81e50fa22fb486d8b0b23420d3c7418c27025200140ee870921e603e4336874c840f180404c86111c3a07965fb906721b6162c5cd8c26833f1ac44e240f1801e203c078874115aa067c7058ac70802315c30082a703b30ac45d3871508ee03ca0cfc099001e2b54308801b1e0a430c5fb8b0b0c02097c0178a050b160972078c00f01e204d656a801a81e3003c7058bf70c22419c40290db2032309c56a826f1e660efc25440999c16003a00ecad5001f03c404c8bf7026a003c56b90d2801f003c00e81d9033d04d6007801d0132067c5fb81350dc22b5c830419f813243720a8c58b1a39026604c8545214608940a840998132067c2d7800f09a618447ff828303ca23a44f289ed13762b5c33386b7062a108462888e70b1a119411586a283cb22e41414099801e067c2e6801d01323ffc8df89ed1fb2269204cc3ed0c221b8458e82130ea645b458083b91a8e05d4586809903ca004c13181a90b8613943458e430d21076637083b08087010c402419f8c0207640cf89ee83b3180445c8d7a803b0074078c56b0bcd007607889eb0c22279400e81d90c02162c401865f068e318a0eccd7501e322e400ec25b145627bc00e80f116161844506865f034727744828207063a3aec0d1401d8c0200743128f491009007626881931e9228ac3088a0d001e00742e687eb0a8209540ec89b2853310d414c843284ab0ffc11480f716322c9c53541d99e920e7448282390f12197c1c78717010a221c44182f508623a4c1ef8d81062a068e45887d482a33dcc62b40938a520aaa00ec01d13ce35d4049401d803a2cca09bc5b1056900763b9801c80db325c502401d9432024c3088fe11456283400e8a1902a21bd45aa87890e2e21b450c8601055e01b200ec01d21b9010e2548bf0803f121402e401d803a46fc0d1401d8c22003c00e839d09a60a0c12a8193003e010c45c89ec80873ffc0c98e1d008627ac3cf880115ae04dc423884f0e0a0bbc0ec40439ffe0eb44dd80430b16091a1d6cfff10062ca420b81458f3e2a0402f848d028901963318280803b3ffc00e8b3303450076007801d1ffe064c1418e1d0b5e134c30883ad141628a433f879f15be019424685370ae2226c45643ad8892328a123ce3b1856091a0eac6c31302186c0ea8246803f007c50540939a7a180200ec0930c0100661f68c570c021e6400c801d01be0eb2316c7730dc9003e007856b001e179e56b84ec8ba71f546b08aae85d30d9c624414f8b161802007c00f05d2278c0a786010c2227944f78d75100218943ee81990b161b3c474841f0e12135461887470c2227946df868d03d2110c1098579149226ea0a7c9eb0fba18444f289ef09161b3c20f84211aea20047848dd9029d0ba620982e8890309d45de414f829e2132174c2e910050aae15587a287cf162c67f42e98ee6003c30885d313ba0ba43a3905317e21dac387852f1b7e07a45c389c90426110a174c5d301e22774308800f0dea1fac4ff8a0d16162fc44028a2b04b6343c1748481032e16bc1f345d39e92174c00745e1850e056a2e9c8030ed615164658c568a832fb43004481945627fc41c87d3150d0f9e2458085117e3d541c7873d120e240a174c9ff141a28ac2459140801f003c174908920810c4641387d485d3003c18882e886c7073430043118ede436a174c9ef01e24102007c2550c220c441b1890113da27f45058481145218042c5890717da2ca41f389c70af2003c6fe86ed0e120ba48dc8869079a10dc0db8e0516ea141623f8274890318441b18a0b13fa310c300436386220d8c30884810c022af45e386250b16328c0cc8d65062a04943378d31043912063b78a4c803f007c50489bf0cc2299c0fd81f3048d0d8e188836307ce12021b1c3110ede12041b18b3313c50d8e59c836289031dbc3088a4c8623184430083110a2628342c589c913de27fc5f68a31120a3ef46288bb50f3a076c18d85548623184450686010b1628c41f3831088933ad40de431193fe0c44515848b17861e9c7da440b833221321f3cc570ac608543684247978e328c3b785450332091a1d6c8ed22da390a1b1c9eb1452))))) (q (q (q (ReplayFast.packedGroup 6 0x34e005800122f9009e71f80d3004e0712069c7d101a503ee60989d281a71f3c332866319fe0a0a000c0010882133426180fb09b615d400d85a700160584069858d0d66312c39c873712960a02069c6b301a503ee00d80010882133407d800b0d6a147c26181610c1a002c0b0815d97fe0ae207dc4410dc6002c26181611c7e002c0b0865f2172130c65285151686163c2c6865112961d3203cc2691769000600089bf198628240058a110d6223c471f8465009732940df4023966212aa000c00b0f2e008c02588fd145e00042718c1313b201e42d780fb132e12ac3178b770f5231f44f589031036072c62782ab0812160c12386030b523d94421827f061242bc15b40fb801628bc27189fb194a1e5c04380fb16fd03fe0ac884302b903ee00580d506f228bc47e87d30aae2f841eb8643105207445d480550fd9021e2438c3c80f3002c2718a2f13f62854876800b11fa28bc2c48d970976323403c899710ae304c4ec881b010e0e4c2ff8f64810f23f401b89ae80f316241e1823f097632941bc8e0501f611fc39180ff0c861fdc1d740018046012c0008a15001628bc47e879700f20454255862f117643b203cc00b145e329447e8797132e035474a85a90fda14cc2d3828f0dea129a000c00b09a628bc47e8589194a42fc334866b0002265c03c8b6d0fee019c14088970922168a000cca50b120de47028b6d0fee0002025c0230096067c32f84e300b6021c00d894a833f002c271890d14062d2c32f8bc103e607ec2e984e100c617d2069c65f0ba5012e35880230096034c0f0819e83cb1dac7f741e180b638fc652865f08ca06fe63e892e833f002c32f86b1121a16bc03c81151296119418a87d50b1e20b463e82a681a7008c0258079033e1ac406940798af20ddc45d888d00f206fc49141c59296021a0cfc00b0cbe411483580228097008c00d86b109a6034c005890d133e0354358865f062a1f5448a894b11ce155c41481f91062012c27b88910b4d034e02d894b0cbe021e71f8ca52172190c41480868047002c3cb89cd11c2271481e819f038a16bc01189bd091607947aa87190e6e452c06981150ba212ac317801b044208e415589bb1aca235c48181e11d750aae40d88d10725088600d81150b5e26842fd90f7044212c43b589b90b862fe41188d8e81a7002c4de819f207a27345fa89c509163d545e0829f11c2262400d8a870fa639fc49780d31741008e00589c5038a273447087a91cf2008c0f282ab0b161fc43f682a105860b5646b83850c850b0e00588e1139a26ec53681708557006c2d7862f1176180c6b288431006240c3b58ebb0c7a3c12011c00b033e40f44e6801b08ca271473c84d3038a23844c481e5055608e40dd89bb15e2398446b802320b624ba0ddc81b05720c2c3c9871910861dac5f281bb01390aae0cf85cd0b0a40f44e2804f0bf643dc258876b09e611f47aa8719212107863418f55053e07820f2c00b060d071600589cd11c227041578d97210234a449787390a122e720a1cd29099104a60f284aa813f1b244fa406587ca050a00ccb77139d003e16185a88017003c492861100ca003c4098019001501960058ad50251002e00788130016019404f851f05da130a04fc00f00ca2dbc0944065801e209403281290882130c09484ed0016071428f4065801e209416a809f001601944d789b113420aac4d4406580ca12dc51442ef8362004c0e1845680cb382c00d8f05096e282c4e389db03f2162c365894b1a060f9c6a4806506650bb65b7852108821b1c27642d58aee027c266852d0985091e70e83fc838b1b1c280409f801e20440e2409997aa120a005c00b013e026400788110db6150c3a882d50ec5027e04f800e8133003c005824716de0262123c00f03960e342fb40998016003c2f682470132138c70e860100b60bb400d806b1416438c4c889d31e0a34c41a78b0f01c50bb62c587d50186158c2cf848b05d90b56007830b10222d946b78e0905c2160c56d907283d7350c24141c58daa1d64305414383621162005c00f0c2224940058129001e204c00cc1eb088218042808019099a00ac65c400b801e209409486110a02130c18a83628003000400540e7870607140738142857b0de42b742b58f9e2dfa158c5db0a2e187214bc709114a2132137c00514b507565d381b082cb1dcc6d84129801e249409441518b6e28c2094c00f104a04a20a7c19903d904a630881931c3a3ffc137805b025228245148ac117761a8c53981458332153c0f6412983261844137805b0562006c09487d3160e41040cc814f056a162c0b28144829f003c0a7829682530ac470e8e690c22064c13782b102a233fc7ff839d03aa32ac09442b18c2209bc3008019056a4344820862708320512137c611141a28ac518826f13920c540a782b084df184450686010032162c13789dc852f282c4df806b1f65075636189c71b223de44c087a1052e07520a2c6c313b61dbc38d8b3912ea051215aca0b21c6328a158c61b14550abe4df858913810546505865702a226fa155c6610a59091e412800e840f162c1d1416595ba3aec20c8cd314b6343c4818165020616cc18841518cc2340c12340198c2e003c41288130032054201fc2071afa00fa153c8550e2e041c1e34291845a300a043c7d5063617bc04340899bbe0222141c281057a) (q (ReplayFast.packedGroup 6 0x1fb2025c0ff048a0f947b2863d0a221e340254245848a0f1c1818638858b0d2416243ef8b162dfc255435d81aa0d74171c4b7130d091607f83c7149618d431c824503621e3417140fb81f6088a1f6cd29194a1ea485f87f709910f9e30f83c687bf20a41168b10878f03fc2da85170ddd0f1611f83ad971e091a19bc60900ed031619b80c48723172c4a691a283af043c1c841d1812e1e2c10640018002005422081d702c10006000801507590006000801502c211042fe87370e72130c061839d0dea11040b08515194a1ea418a865f03a21f521d8c03907590ebe26180718a1a2ddc0b0400b801601c21d6c00b0e4d0e9600585868747002c28d433580160cd21cfc00b1ba90e3e00584068717002c85041838016060a1b7c00b09690d8e0058b5a85e3002c17840e9801603a20f3c00b03cd0d86005902886a7002c3f2434980163ec21a3c00b16690cde005864c865f002c5a5431b8016411218cc00b1b710c460058f12860f002c32342fd8016191217ac00b234d0bb600582fc85d7002c6ab42d3801642d2164c00b08050b1600584ea8587002c80a42c1801615a2155c00b205d0a9e0058ff48523002c823428380162eaa140c00b202d09c6005908a84d3002c2e4424b80162432123c00b146905860058160847f002c4f9423d80162732113c00b133d088e0058a108443002c51c421b8016280a108c00b143907d60058a2e83e7002c4db41e1801627820ebcb8d0a01030e0058766816f1ce42374015802a271405b8001001628ac8888ad7145e20040cc8e8b0bfa37ec6528dfd12ea46da05bc00b002a44040058015145e14cc00080b71eba07d427140b78016078440d8015145e271447e8001182632944ec8dc9023e27ec0f9862701861ea46ef87170e12212c0fd85990faa1fdc8db803d0fda02c405b83330d3e3d1c0eb41fb8c3213543ff834e83e73dac40088050ed610246bc81bb903606ea0f0c5fd0001074618a865f0ca219d4452887903e60a420a2c00b21162b040a240db81fe0ed46a381b10c72145c2da404b8c7216d200ac00b01b600548be819303c1005606d8001002a1ac402d804b0bf904de358897d1cf2197c2b681210042105c46b823d0531048635888d7030d012e358865f08ca25f473c856d05aa012c4dd40158d6204dc00a80db0002016c2fe86b10cbe15b4232804b024106ee7f7820d0b06326a090c1f70d62197c23281bb137a26e405381d11382262409081f9125d04867b585c50fe20ef40b7816d0126048407b85c309ae420c79f41f98c4e108440241f79bf225b4358865f08ca39e4497882111a9074640d8725072504de29980db8016197c35889cd002a00044be81d101b627cc10d800b13e61bd44e68797026e17f400589f30cbe1ac4232897d139a24345f68709114a41aa09bc00b0cbe1ac4486831903e623cc1a9832f155a1a0c0b782d281b7002c358865f12fa0744232890d026e16bc0fb8a391aae2b5c400819901b61c220fbc00b03ea280c2fe87970dea197c358846512fa07e455686830fc614ac63e800b121a1bdc38488c104ea07da0fcc00b0f2e1bd432f86b1121a07cc63e86ed0e1207e443088a500c612243ea8d030176149433f41f9801607ec0f9865f121a1bdc38488c1114a1cf43ea827104e907d67b582b8826f002c358865f12fa243450e81f51472355c56f8ad71002066409b41f583ea17f20fbcf570e7907d60058a1d0c4234f42c8876b0f26423a0e8c00b08ca243480a880d1002200c0cc870903a2036e42683151956036a0e8ccab006105262148026802b00540a48f5d03c1009e40d8be50f861f142be80268293002c0a4917d1b6626e4000903d1eba43dc0e2c76b06b506fe3e983251a5220ec37b87171976229c47b87aa829300540a4810d1c3a39dc5c689b0829304344e389a11e663e8440083ef044e088c7aa892d0fde2a74401839f0a45047e79f860f0e8a0c24030880b118e2f92030c58511010056005865f136e3d74000843d037e00546ab8e4e802b002c37a89b720f2369c295865f08ca25f44e6859b0f2e00544f9806117da17f2030c6f711821cf41e682eb1222237c030811f0495005600589cd136e41e46d3852b0dea1e5c0a4890d085e0c5400a4149801624340a48d49123506fe005865f202a2a620cfc31715cd05261e28d5a828b002c4f989e12116052206dc8a50fa9034e00589f313c2422c18b83bf17e2346c1968375058224cc43d82c480c301840fa82eb06de0cdc21b831b036e212406d408997da0222049c81b03ee00ea044c72f16121532041c409198901960e48064804f0c0c009400180160004013856880ff162c044404781aa12aa013c00b0002009c4df8a091422283452c872d13ca330c73b89a900d63a1c4e940278016009c8808001004e002c8be814520ea29645b94027801610bc00080d3032601fc01388fd145e27ec5159111160e32947458dfb1006194433e864f033220d44348ca7010620fc42391b709aa137c2e0804706c20322041c8031ce60b243d1859d08da1aa2013c00b00fe034c0008211004d01fe00580010326034c21784d30036009c47e8a2f145632947458dfb22222b5c32788010332020c41f8847236e0fec35487a31b9208a403f4083810639cc04940278326009c0a2c00b0326016c6ab8fa110061da4400865f0289) (ReplayFast.packedGroup 6 0x1e4c1d181c90ab2019202ec06b03f90066061809500320614021809d01a6092c11e823f04e20c5c6ef8b87033e0bb420d8dc903a6052c02e40d3813a025415f916a813b0e2c04ac019008600043388797012a238411e89b9013a26fc06989c101de26f435e89070fda0a543f883c907960152077c1c3103616140a240d396da00bc6cb82b30fe10276000860f0c26346431f4095803210bc0c280950086000433880d3062e03bc609824b0446162c04e821b014e2a9c108866b0cce18dc12381350e7e063c11385d10216170c00584d70512132a0c7c0d51c0a2f841988487053a193c33a886510e206e423981fe813b03bc609881b038616140a282110496027439f82b903be18ec0f940ef9826183c30983f507c9034e3cb81e101de034a0a2c6370b9a1972077c1e1103602540008649048218dc2e286131e7e1fc43b08309077a0ac45a680ef0b85006600c80c28173184c3b08f3f10362f94697857d213e004a00cc0430002006416f80b9047903ee2e28f3f0612184c3b083c70f9a1f146368d6f0416195477982e100a2116c8578263073102e60f0841b1b9202e411f814517da0aa205cc21b014e078418b818f01f6162c5538b7f0cd602e20c7c21b0d7a07843098f3f0ec20bc41de818f10360f1c14682aa85e330140f4818f0db90b7e00c8001057e23844dc89bd0d7a1fb457c82950e3226ec4e3881b17ca1d8c6d9420b9e7e0e4410586f30f9a31b46c78641165a170a15fc04321d6304c40d80010f2e034c30786131e7e1fc43b08309077a0ac415f880b07ea0b661cc845c857f0a3416f42b19036072c831845913461024782906e813b078418b809c819f365c25e82be8033000432480430032092c11e81e104460ac411f8271077e10cc218858b062e0cc40678d031bbe19ac3d586cc85631924111858b062e1b641e38c51048d006600c90eb000226e447086d9078e271c14a86bf02ba268214ac7ed0fe20f2c20d848e8033304c00c42438db2090a00cc00100321b641e3815d05bd0a4e10880a7043509064ea80a713a1063e36d83e481a723941f789d2813b08441118d21048d006600c81e08097206c06b8f650725010e0258161098618342fe804b0986010c000809d0a0200cc0c786670a3e034c2678293099a034c267824101eb2e0424140d3813a00e428084cd01a6120c06a81bd04d6180c2d485a10ec2407c3e98eea8097012c021800101ea0a54157cf330fe903d6000809d138e063c25b89a0809717f402582af01ea0ac41118211232a091a158cea916ee279c8ca89ec81eb0abc02583c50bfa010c02582af159e16bc1ce8ca52266005c1e88a570f3a0dd41b98903109a3f343ff854b0a9e199c60580f5079e1c1a00bd133194a23a44f69019062a049400b8c0b18a220bc1ef8642855f000402182958e7e03fc30185a90c7a09fc3b584f480970004021809d031e17f4025829503fa2cbc15784b713fa00dc50b42af865a343214ac5fd0086000404e818f03fa012c1208295044e035417842958002010c04e818f048217f402581fd06ba0a5425b8bb3142d0a560fe8b2f135623ec1f64241903622ec0e586310c6616a417d801283fb26a425b8a0a813b1cfc2ff82b10b51012e21780430bfa0004203809d0096034c0c781fd03e61afc15541fd994a23641ae831506620f5c0fe9129134e26c435e866718fa239c1d041fd896e27f44cc808708e6193c4328ca6831f035c36d8f650c061d8416c40d38c5e206c0e58c4f0b0615f42d48f65036234da04ec06b135212dc505804b8e7e012a021c0c30bfa1e5c04e8043031e034c120823c831f00040c7823d0446086c108831b03c20d8c35e8e211ad20ff45e88ac50c560784125841b086a1c5c0f98d490c9d063e3cb83c311c226fc4dc89c1055e26f4840841b16da12ec6cb8d2918421af437687170dee050c6468861115e0f240c785730fde136414a847f03fa0ea2021c09d0bfa100c069823d047e088c0f082710085034e86280d311c226fc4dd89b913820abc20688d70fde106c61b814288070004208823d063607842018f67048d100e40d873f080510461e188e1137e26e44e082af210234a420d84c9051e16a21e1cc131faa23944ea83ed13a5034e609838a813b1e5c04e83c3047a034c11c82c4878702741e189bb15f226e21e1cc25013b16bc00083c3080e02744dc89bd1e66271c33386bd0d4612e4208409d8002101c1e185fd013a088c10d81e10586091c33386bd062e1a9410f82ab080e1b6c1858437071a19642d4443780a2089c775826288232004401841b083a213204ec001080e0f0c2fe809d05bf304c4d184b713b5027640d800106160b7c38c87610392027216fc30b00021b6c40d8ebd1ade0b8416f892300a2098c0f480fb18263c145f0898a880f101c3018760878717f4000873f080e0f0c4dc8db30db610421e1c0010bfa0f0c0f083e5086b1cfc40d86db1d7a1dac14188028787000439f84070dea206c338879708221b6c07d8c13194a2bd44e889a30b521fc43f6828f06120ef402a880b08b2164c1e144118e7e2a246e944079036100e33b8401861216a21fec21b04220b0c257824687f71afc196c6bd134d090611f821b0422078413880d306c6106c5aa832d0d7a365c5c3824111b50f9668c81f2813b3a1c613809c878f1cfc013424581ea))) (q (ReplayFast.packedGroup 6 0x5433880b3069e181c577822d07ae07fa025c28306c1010e00089c91a8a26e2000c01b000100fe4808a1713fa00dc4d84019898a324200bc211069200ba000c017098601c400b80190086000401f84cf0c420194266835f099a133c26180f50db2161440d84c31176072c0258097084a069c0528501007200cc69286670f8601a463240a5884a1b6439f911b12821a4425084970335025e45d85e30db216142678591078e17ac28080390ac213c423e8161099a07342d283290fe501960218017007e133c00086490dbd00fe00b84c30032010c000803f099a07ac18a81cd0a021cfc64982dd084a019201fc0010086006404a881b002e130c28a81610b8a017439281450a0200e401986131e7e03ec3b08309051e199c3f981bd0e060f6413584ff0a060adc328827503d21a2468f8332802f010c01f8017012e0a4c1308b7713ce029c4f14097802e00fc02180010ce2134c3248097047a26ec4df89c10c422db40178bc91bae105420b80ce812f192404b824b047e08441118621005e365c19a8801082a105c25e869b09021c2204bc7970c9202e200bc03f0086029404b801711c208f44dd89bd137e241c3f883d301ad005e04b80a5002e061401f804300020314125823f0436088c2c58907026a37243ce83850e12218c43d8643079a04a411380bd058904a6702850506e103163cb80b996ee23a41f789e4812f00fc00c80971aca2b0440181c5138d025e00b85c5014a00fc0218797012e0b141cb8dc916ee0fec029818513c6269409782290f520bdc582824901ee36b44c64097812e0002052c0010c921b6400b803f0086029411e82c50446162c0628b7f044d029600086490db2005c01f801900861e5c05289bb025202e41734129937e162c4708671018a262439d859f0fe21fb45c781238a560f4c02a40a58002192436c8017007e010c5bb80a48173173432486d90c6e070408585c30016060c05c80ab09ca24d434940c58b9a0704085804d001602e2052c5cd0c6e27942c58b7f131a070408585c3001602e427280a4817312b47f9813a802f00fc00c8043002e02e4470823d137626f43ce80c5137e1fc448383d305a903160a282ae817302e400b803f0032010c16287970252048c062414587ba3cfa094c797022a048c7548b7711d212aa091cf3f07ba2ddc06940d78f3a0b52069c9e3134a27b435e8ab88173005c01f80190086000405c823f04361af46e4879d17da0e14384886310f602f4113823f17da372412583491722201418a80f91bbe07ea05ec23f04721e5c08a80970692088c14c831516b206da05cc797017202f4062c8d907de0dba05ec0b916ee000436d88e9131a278c35e8315194a377c6e487a918fa1c2437688690316032426a861903f61dac582834f22660e2407b84090e7e015c37980c4817300043cb8115012e04a475440978c1e184c1fa4017807e00641ce80430002192400b88e1047a26ec4df80838b161fc43f683d307aa1e746e48bed008f0b5438b852b0a4a21742df4017800200fc021801701060b1402380008107020c32480970446316c1234097812e162c5bf916e812f020c3248ace8107173436c85850e7e090c5f28e910e1e1f1c009855b04a613e200bc001007e005c1628001007e005c023cb770fda269438c84b71f9a090c5f287ae802f192436c8585111a131c0098047078a3aa45bb8016808f1cfc748403f8032010c000803f047a011c4e080a7010626f2023c23d11c210bc1ce8001012a26f404b842500ba01940234097847a000404a89bd11c210bc1ce80d301ae011e4df89890b161fc43f689070e7622da01fc44f007e00640218047084a01740328097044e350c1114097800209b43388797194a23641f781fd0dea27d44d489910d7a1fc43f683d704760152032c6370386042c62781af0b0605dc1d1405d8386206c3078d79118d011e01f842f0032010c0008671008e092c10d86bd00ba088c2c5813500ca089c06a8e0508fe025c0f98473008a25e415e81890372063c13a8866812f1b6c1e3911f048d019602582dd0556025c032405d84361af405e80b90555011e01f80190086034c06b88d90002011c40d879700ba0f1c032873f0d5a07441f782e513ea26a483b8249132101965f2881b002606c418180650ec206ea02ec05d06ba3a5206bc81b03960b7446884b2808f1e5c035858b0b42009402340d3903600042e28725017a184c79f87610612035c16c86551fde1dac401840901a5035e40d81cb19ce12cc22c801300760eda069c39908a902f640d86db01f500fe40d8019073a010c00086d90c92034c1258223012a084431080bd0e7e0f1c15c81df030a07cc3b586bf1bd62b0c01f40bd8002025410886210c92088c2c5824b0586091c06b81f30d7e314465d84bf097a11ac05e880681af206c06b82b900960c2c7b28761039211642048280812b03bc04a40d380020064021808381061094000826d03861b6440d87f10fda0ef438c845903be0c246928c8b02b6085c24b86908107025436c83c709a6206c04187ed0e32077469e8a17096e26aa041c81b01ae0ae418587931eca1d843b580831005025636c881b012a034c0278123013a3d94222916681a7173432486d90b0a206c27c84ad098e0e8c009830300c9027640d88bb039612cc01d40958b9a192440d80d70616) (q (ReplayFast.packedGroup 6 0x2f943e4406180d201841f281e080c301a47ae805b0b5e01842fe8005010d01860348f5d00b616bc2fe8005000217f42178f5d05fa268c4ec80610f2e0dec8a58dc9045236dc0c280ef13160bdc12489d0810f3d7402d89a313b2273c73c914b1b6e0b52030c61305fa268c40d84b713b6210c5f2802700c210a2034c069010b07d432f86b103c2092c2d7841b08ca0c746698ee91d761f54116829680e32bf40004069800201a42fe8f3f00ea024457c88e903ee27aa002c06503ee3724858831d08323ba40028ddf01c501a6000823905fa23944ec8797026e273c1858f3f0fda14cc1f987191016080a02cc05b03ed010e00086050121006e17e88e513b21e5c09b4015864e000600a83af002a15e40008069010e016400d808511d235d44f2804300922db46528070810b22e400d4043802a15e44f280430109016600d88b900b1006e043801b00d1016600a8579010e01a400089ef00b217f2043c015000201be1a4836080d300540008d58803700540009074802b006c000801509da021c28f80690582130c061851502c20c54114806f069e108458386250179030e000801502c20314053c5a9014e175c30e40a78b52025e1f18836810f01a400a809700020b042618161014e0314266848301aa021c74a85a8814f01a400a800109da0b0426181610186029c062c3510fd9030e0b08515160e18943138975017b067438b40978002005427680970d76147c034872509860c5479f8229069e102441b8ba90a01025e034801500020b042768161012e2e0c28040979e7e021e3a582f280d300540614065883a235202ccca51d162bcc02c40218042261202fc945010101664ba8c7d0061010e2c58dfd061e06744ba8c7d0e2d00c66fe8dfb03550056021801503e60004110823d00ca089c35b824b05d62004401819906f20c54114864b0e9e06cc582401580860194113801504220004110823d06f21adc12582eb06c220040cc8101024a32ac63b869f0061005611c80010086088411e8065044e0de435b824b085e16bc17588011006066418a8125195600542fe8dc91bbe1c5c38087ab10c6032470d816d194d0056401823d044e0de44008199002a19c4000822104460d4c76f8d43053a21340ff805f10de21fc02c40658002010c110823d00ca0ddc0f986b704960bac400861f00d2012410840698ba208a40f88b0480cb019403480010086088435b823d04960bac043821115ae200418a8199083e18a43108709014e2b0c655874d048e1654628408780860004175806500d2088435b823d049616bc56b8801062a10240cc841f1956021c11180971bbe37f410e4097814e21342a78310810f1c9404b406980860004025406580360052021c01b0085016686482f90f45010e02c842f0002021c47085b91b262e0c56b88010332010c6fd8dfd0f5232ac38b8709114a21b44aa80070c9e2a6433487f10a0e05a42f940078f521c04454887b0e2e21b43848cab114a37ec5c1806505f21e8c3f8857102d213542f980070a0d010e043805915ae00042dc8d9310020664470804300d218a456187a919561c5c38487ab005a1654081829a80d32b5c400819900d226843d4834c80d32b5c5c189c7100217f44df8dfb0332238400a842f0472029c4c487a9109a017c23290c90f9e1cec03440b984fe16a2043c44f010e01646528e8b1bf61dcc6fe88010c4e0c543d48ad9035501c67458070812f072c1c68f8b1e7d021e02c85af085e021656b86b70ee620040cc8e8b1bf6329418a841f15b221341a5806480e30c5456c80648087010c02c808500e2304c57a89a302d62752042c05900e2304c7458af5134602146528dfb0c9e3c14114906f160a06546e4806f0e2d021660986b7134616bc3b98ad710020664782822900de0aea038c059047210bc6fd8ca51d162bd4032c6b70ee625d403440598002272402c89b300ca266c7fc800100ca266c4e4805906ee26cc35f890500e2283406a8979062a08a473f87a9160a1d3c38b80f9105a2312038c5af000201944cd89c900b20ddc4d986bf120a10bc2fe8315045204bc6ef8b0501fa03e46e487a9118a1c2417b87cf11360d948664065889e045400089c900b20ddc4d986bf00e224142d785d1062a08a48378b05081203dc0ca8065141a0fbc31785c30f521d3c25886ed0d4e21643e7825480cb3cfc39288371f79016600d8239000227242178c1313ba019402c806b000227244828ca51336005433883150f5231f404b80850d7a021c05c81aa810b298463e87a9062a329406a808516561e1c2a78b7f0f9e163c2c686ab045a0a8c0ff40b9856a1192042c6ed0e1221a441a818b1d8d016600080651336016450c8c290bf901660008065133627246098015120a10bc2e28059062a1ea463e851313fe034404b85fd1b92377c37687090e2e2184434864f031603243f681fb029a14942f840658002272460989dd002a2414032806b07de0c540538a3118a23f8400080151392304c4ee890500ca01ac1f780a714621ea465280850a2602ce24787ec814f0e341274085871a0602032c0011392304c4ee8ca50002272463e87a90b360e340e58115047217f46e48f3f0e4a02143768f8b10e2214c2048064814b18ac20e8804812f0f5c3f7829f020901c660989dc80d3193c48e83450f45019600083150036) (ReplayFast.packedGroup 6 0x12c67480010096001400880530006041408a801f006a0d640af844300b20dac06b40598002072c2f28e570ba2039c2498d71088d007e02580050006016400080350096001400182fd05a6007c0088105068e0dac04d401f85a62c5c2c480a5003d00d60258003006a33a202cc05923a60dfc2a940358096000c1ac803500a600040e580a88097021c002804a81af001428980d7083635144ff82591fc228643c38d290369035e00289dd13aa035c4e8408782ba021c0afc0051ffe410412c8b832139021e0008213010e1d24555415d800204fc11c800500060bf40ae82d305fe0d1c02580a50137064c02d801502f2296c66984191bf2106c88889030cbe39e40cb87310135007e00f81f4814b42040c9805b06260294166815f145505e62c588bd150e28aa0b5c0010dc244ba0aec36d03cd04e64208000820b0dac0f940f99ae604e202cc1f306fe089a002c00306b2016489c8bf7000a03e4082800306ce057200fc65f003d05764e789eb0cbe0c7482640f980020fe41fb400580060d9c001913907ee0574002836d0f2e23a44f284ab0fda406438c80f882bb0d9c11f41418d62265c1be89ea81a305e400040598006016406880f186da089a068c00100b20784001835906d607cc03d837b02d60c6c1c74035806a000202cc0010f2e000c0a0805901a233a408a801106f62cc425580f081a3000402c881b00060d6467481cb08020604673405980020504001807b01a2060c819815d0d6201641204183800203440a08797022a0dec4918409004720140118621140905b60008f751866080c81682e10c450506000881b00060d640b68ce9002217440e580530282042c16e830308ba060629f845a82db1e5c001835901a205ac09f816d0b16167c014836d01c105b61b6899082d70004491811702d606b42168f750b061a1a068c00100f603443f6416b80020e9c08b415f92da061a0adcbbf0001054636c8c94829b15ec3c587c6827300041bd81cb044605ec09c41438b12050a09ac1350001052e3998729146102be00a87f1015e169a048c091000105165688684827f291c000413b8e6a1fb209ac5cf1e7d04be00080eb059504a648284ab141904966fd80c88237000436d8450820b3e54000410180220002070c4ab1321020e55e84aa800b2cdc00040038006020c13883610002020c00180050522151c16190da810704040018bf701c20014082811b15f2001400180e117ee0414041811b8002273c4f2831d0b1641bc62889a50a8e27b2082c10515f204141ab800111ca04140018bf701c2001439f85471646268c1fd89d120de0ffc28e87d10fa60c7c1908f1f0f122fb42aa41058002000c5fb8005139e0c7483789a50a8e4062041c0e111ca020c4e940e181c204060018bf70fba2b5c54d40e1889e000c5fb85af0202038486d90190d320ba4613410180062fdc002873f01f316bc86d8cd916161dac3c487110e1e213428b8185002609e42d440e1800642345a2866717522b0423280e081c72bb400040038006012c000800303c2001403d83e4818b00043098845147e01e4221408780023dd476c407f8002072c1c185d10281000e001844e80cb0004252849d0d120312030c0df027d000e030800314b61a6477440038b5e0184071808700ca04148688625063a296c7418d0f0202112c384800301f201fa082c001010e038c03080050ce21e5c03d84051bf21fc43f6858b07920c3c2cf852b052a0152081c6d901de0f1a080c41904dd03ee8c4807681c700040308005010e184c79f8075042a0fcc06a8079000202f40718443108a054446c88bc80f300042518079059d038e574800081ab00043098f3f00ea08543b090250b56057a043c0610b5e021a030c015085e001406a806113aa038c4e98b6d0fda08243f840f592ea1322071c9d50bfa3b54120864913b9035e3b985e915ad035600086bf0d6e268c03d89dc80c32394217806113a603543f887ed0b160a8427780c881ab001406a89dd0ee62b5c4008199000216bc2ff8f750f523b64426834b13450356000842f0f2e01ec20389a313a212dc4ed80c3131601143d4802184520084067cdf10e9e0eea030c00111ca10bc00286131e7e0a3c2fe8dc900c2033c4ee90d10ee62e0c313800713b608e42218844819f000403a83f3042a01ec3b083091d6233047fe80c5811a4092030c061000102f600083830b960b1a042c77312a901e65ff815e80c3192425185d50b9e2a4200fc7d506461ac432f914f064a34a467f841b00f2007c0df4005800a113a00dc00107020ae42ef85a8800b0214030904f010a018400d85af0d62016c002401b97ee23944e786b1003636dc1ff88d71d72061a030c5af00c2276447e8005800a021e20c831d19a63a0c585808680c301842d7865f0d62302473c805b2296119406281f7019e02f420c81a2817b1ac402d81f70fda043438c914b0b5e02f40688429004e061420c890281a3000440d810d07020442067d0e3063a08aa062c65f0d6215b402d842f00c20bf44e988e7019203143f640c9802a1fc40578e94818b000400a810d0e321ac432f80bd13a2122c5e080c31316014406289a3150e0c2c0d081e50cf503160f7811b0dd2233a061c00110360e0c08840bd800218bc086881b0b9a1614077865d00d2113408840879d762132034c719021a)))) (q (q (ReplayFast.packedGroup 6 0x1fc415080d717da04a44ba8030832b000c008800f031f1fb40b7c719054e16a413f80d306a9036608a85a102de019c32888a710a2314c06c413b934a26a415289aa8223018c56b40eb8fda1c6409d40d18022003c00180eb01a220cc3f6853b0e320a9c084825f022d000608880008143028400040c1818200020c6c7530001062e7f480008313151c000408b811600020c3cb1d0001059e0b3800083070dec0004113822600020b9c173000102d605a800083033a740004119823200020bcc4dd000105d68c1800082e310e4000407b80f600020b2c3c10001058e3d2800082af055c000415f8bca00020aec33f000105162078000811b023400040df81be000209dc921000102fe05f800082633114000412b84ae0002093c131000104861018000823b2a34000411b9db6000208bd0350001043e29c8000802b005445b41099d2e0002083cdc10001041674c8000820331ac00040fb823a000207cc82b000103b6076800081d703ac00040f394ba0002073c015040103761a0800081b70cf400040d9802a0362069c3e9000102e61f0800081630ce400040ab842a0002052c20f0001027e109800081070e04000401d870e000200bc3830001003e041800f002e0a4c0078083003a046c0f98011047e04542d78bed0f3a3724376885906920ffc8378321020d005e001801d0236003c0f986bf010600442c2801705561cfc01e4083801e000c00e811b03e61afc08d82ab004702e4000400f8046007408d83fb001e008c001801d02361e5c041806d089d020e00891390106279447889a913ea018c5f687a904523d8454287d106420812041c115010501b600080eb1f1e3cfc252888a801f113c0018023003a046c00885af001e200c3b5806d203244a4402880316161e24426819707fd01b608785a8801f16bc0018409001e449c89980d3223a0b6c0cc83ea801f03fc00740638826279201ec0010db22c742f28233005e33440a8825717ca01dc0a980dc805f000439f8c930bca0c32011c023003a00440978797022a00bc59884ab00da2792017c0010022007458e9139004604bc26986710f2e04542d7802f13ca04044d4402f802a004408a8003073a162c18787ed0fe20a840178bed11ae011c585892b00aa00f429585250b4a11c40588960808f235c5f687ed0fe20a842c5830f00060e7420a8dc9008d00be00a87ed0fe20a842c5830f00060e7407381710f52372403186270e2e221c1ed4023803a000436c860319a203ea00ec023005e088c00881f5003a07cc134823f022a0d245858805013e2fb4310879d0cbe0ffc37688e704b9027e401876b0c0600040f98011047e000c15583ff014a210c07f823101ee227a017c0010022008c0fa801d04d2000c07585fd069200bc40182110ed63e3c79f860f08fa40d40f4810f060e1a0a011c0ab003a008c095879701f2027a011c01d01b602ac2698797002244e408a8f5d00461fb42d7805b01e627ac4d7810184522fb43d48dc908262e6455486ed06420972079c0110fe20a8439b80e7009b2fb402640e7802a0a84001839d13ca245c2c587a91b9205c40b781690c4e16942f981270e2d02ae00880db0002000c79f86130c1e14cc1f4827f0766069405583b902ea1c4c0b180f280473d740088115166212ac3f8802313ca28241e98417009902e607f85ff0b523a5c6aa409f80061fc429983bd00c303fc05c83b8809b0f540c3401d8002039c04f81f5166e088c2c5801d150e086a00ec00100062cdc04f81f501ce0e1c008804d0dce178c2c2832b111a007427484fb00ee11d4123801716e214f474f810900c1027e073810500022cdc3cb81150202020c04f410581ce040400086e70b0a178c02684fb08fa2cdc6ec80048203000459b879701f3004408a805b095627945048bed1cc20482073c0110006036c07383c4803b2234258801c813f027c50440e7800204c42d440db802202be2998003015b02b4052c00101fe0292056c00301fe23441dc8d47076a2c3421585b503521c3428c870b027218f2052c28714963a5c3a180ac802300041c1800307c20cf406391190022088c74a80ae802300041c1800307c2004419e80c70e42460c05a80df2232029405781cb1d2a0634000807300060f8419d8d711d0210fc7bd876b16bd02be0008383000600442ff91828153269c25b89fc8137012c22740118002000c88c80af0136088c0fa81f307060f84008821b065e30ec6c1409b802a000405780030136109c88c842f073a257406b80a9145637ec3f887ed116e05bc77081648153000404d80af084e000c008911912ba035c054834681af051448240a9885e02a2057c0010006446403582ff01ae086c1c183e1015e3a54063834303d20bd206bc00101360bfc001911900d610bc08a80d70252162c001839d1812167c47e89fb090e04ec06440d7800602be000838307c2426c2d440a98fe21fb41508003073a1cdc24580ae81370004001838307c2026c052810100a6072c40d87b90966115c21282dd042203e420040a58002000c3cb911907060f8408a81cb10361ee425984570812109416e8b31080212ac0178a0481370004001838307c2045a043c00100060f8407f8a5d08120f9c402404b80020f8406d401f855a0002002c6b11411000e001801f000a14d412d403593520dfc4c8401f8006) (q (ReplayFast.packedGroup 6 0x19e0078067224e1e74481806986ea03341de80c70319019e007895080c323a44f690190cce2ea4232842103d9009e00486710b161fc43f6830f0542016c46b8dd90a56009c02a405f801e000c01187f1077a05ec0c6405d8a62042201ac035004200240078003159e01241cd8f3f00ea02ac0824049813e1b6c07181330ec203b408b4035889e00240c48021001e00d446c8049132226a43ce907700c63d845788b9907fe187c32587d1064203dc07e8f1f096215542e185cd13e90126004873f031200840078003007f0e6c119812b0b8a051400f80ab1e7d00d6004873f031200843cb800f000626944c689e51646017401f89e2804300240018101006a017c007801d11b200840248bbb0cce2ea45608465029d01264d88a1704522f5402487ff032100860018797085e00d4004810100be007402d85af080e02a402d87a900c201140104061936244b456082db0815017e01a8003085e1e5c04d805b801e2364001839d0b161fc425587ed1bb21cec2958014806b00240018101006a03540fe4035801200d4026844f0012000c08089a9085e1e5c0258dc9012a27d402290770f5207e40e3404d81aa002201fc2290f5207e402280ce806b003c06a8990803b003c17189988023162c39d40098012007411f83ad0012007403780090022088c00e823f03ea000c011858b17da197c4be84650e121f54125822e803b002401a801d048e0b0c00881f5001e234c155821f01060c2c07281e901d22ab438c82b8806b00240fa865f0022088c1258221073e0bac1b086a30332153c0f68c628053206c03580b90106029200ec0090022000c11180b900c207d432f86f51b9207e4139401180120044037800903ea197c00882eb027e393c0f940118022007400483c4803b00240088051055500460148009001e089c008801d03e600d46148210806b08fc0fa85c506922bc411483ff0c3e439c62a401d803a000a008c011006e000a008c011089d00a602e8002804f022432140098a661bd40138035001200a4169400980be00d4007802703ce002461483188013009c01a842f0012003c02d85af03ce07e46e487a90e021bdc435889d007e26bc5159111045202146f5821901ce327a01fc6f7113a1c5c32f8c090fda15b44d982f7016e08a462a82490fe213040b4859708d217ca01ac0270006063c00187ed0e3216a404b827f03a9009e37a803f004e00d40078029132230a45024035810e02ba013c03f0dea009c02d80350fda1fc4150802913ca01345044035815e009e02d80030172002401f804b0126206c035800f0fda1fc438c82a1004e03bc2c285cd17ca004c034865d027a0b4422680be804f002437a803f0f2e003c214802901c2009c01a8a09135227d40c28dc9008a13dc497403f807e017e00480030fda1fc438c83bd1d020694657810e80bb181407f8109077209fc19b40379ed600da021c0b902ae10942f0403f8012000c3f68719006f01740a4881b023d00a62c58003073a02443f8859f07aa0f4c0148e950fda14ac033867d114e2184238846300bd002629980370192002418c82d32102162402d8003073a1fb43f88959002a0a845aa8abf11ba050c70080d88013010c01b80c900b61bd411c80030f2e0304056800f00b6000c1ce803f040e3a543f880e111ae0f4c2cf87ed019614ac2af805500ce19f40048c8d1cf6229c43080810a9e02ea064c6f5006e003c001839d0192079c169805b01a2162c74a80910fe21fb46ec873b01960f4c29580670cfa011c2af88a710c22c2c004830081a3010c06487ed02de000a064c5af0dea010c01b82390f2e032402d80c10b161fc43f682a10956024474a8dd911ae032c2958055051619445438e7b0ce612140ed889b0a921a9a060c00f132227940608a088177141c05d40c98006010c056409181221fb2021c0430a65029607c830b05de072442181d08087010c3f6406b88460a140c04043800600dc035842f008602462c58003073a1fc42cf82a1005201c629580c88087000c38c85a9017202941829038806f00dc3f6401181221d0c0084037806e1cb447e87350f2e08e48888ad7082610844f580431bfa001a028c051000500de01b8071145503061be813680e324140078239000629ec09b89ef00a301c40b1403f801e263461489e6806f000c086801d824e3cfa008c003024e003c05c80830616044c04881670182324c24c850f08f608dc12684c5036201440458ccf04cd003e008800f00de1fb4068803700220074598803f0e6a04ec0688b310022003c53580df0fce4204315858901e9037e5988a050896012201fc0d1001e0044598913913de28344d98f4914323f8446b8b550f3a3b342644037803a0444068800f025e110c01b871d007e057c79f403781a2003c4d98905143200dc4ff401d82221c64068800f000600740b9809f030e05d408d8695018e11f424d852f01be3a7c771900b0b450446088800f01a2004418c862114d504460688011001e17f418c82d3162e162484c831311ae2d5406c87351652132206cca2b0e7224ba068c0d10fd9035e35b827c81a304540018011001e034438c80d700da04a4399871d0fe20a84088858b061e036206bc5d10c5e17fc2d4810902ea02ac0be8117034a04b413d85c30d2a11d406f40d18fda0654068800f0326004408a909911ae) (ReplayFast.packedGroup 6 0x2e001800504ee002c57c850c8017000c0058009001a00ac38f400f90ae136a006c0010012002c008800f001900460018009001613342c583ab0006000403d851f04ee040c0158053000608a420c85d900fe03dc790400f8006009c266400b800609dc00786c5000a000c00580a2801f000c019800b000206243b58f3f0c2602ac164810e8017000439f8b230012002c006c0030081002e0018277000202f400584828013113c001800f001a000c007850d04ee0024001800f0a1a09dc00081890ef1003e0028003001e012c051400f80060ec4001827714b6000c000873f00f6147c3b5870f0a22000c13b84190056176400b815a8017000c000807b1b6a147a000c00b0002000c28684410ad62bc4313862508ce003c002400b8006002c000800d8ad60032007c7170fda001c00288d7016d003600180230d2d002e00180050002143457c82768013000c357400180061104000800d001e147c35a80110026002400184cf0c4213345e884db013201ac05c881b002e22ec177800b0aca157466f807302f1004e001800100221104006800f0026000c266858b002a1102009c0030882147c35a80b9013a013c00485cd01de161405c881b00d6024c009865d0016131c0e480770a76319a008c00308820004006800f0006110428f86b5006e0022007c0030172206c01481210726022c01c8033039210240d8813f001e00440a3400f8006003c266401181060ae416885dd020d00360018001001a004426640158006133454384da8023000c2c583f0801f312c26d400d8006060c24182770056106409f8c850a3d000600184410bfa00040118501001a000c011850100060014220801b09b615d466d4001800609dc01580010a3e000c22086b50012000c20c80c30bb100060018001007217f4220865f001e136c2ba865a801f1e4c2ff816c8003206c0418000801b3c3c28f400995721402003c0030a2900160b08003800a001c00180090d6e1afc11081f3020206241e24009800a001c00680d7013e00242dd85130fe21fb41de871901ba0b5c047400d802200240028671000e1e5c00e83fb044a223c006858b001e16843f8802507aa0052007c0070d5a003c001815f0e7e33440a8801f821201dc1cd8170801b0074004801f0006001c11283fb000a1fc43f683bd0e32054400680070d5a003c00180c722da169c0f18d86803f008c001401d801200140c4809f0022001c3568acf0fe20ef406e82d70d25004600280090022001c0018101044a0fec06b8021085e0e7400e8d9f0fe21fb4150871902a2007c0388dd8803f000c05c801f001b046406e800d01561b4a00fc0030172003c8b6801f03c603ea00fc0070d5a031c0588eec8023001c002800302020fec06b80b90d5a01ac0af82330e7e3344095815100ee05c40218155002603cc21d814c8013001400380090a26175406b4009800a001c00180490c920fea002c02d006a001c00f8009000a18540c98533001e236400380030dea008c2558dd90fe21fb4008852b0cf20a8402a402d805a14cc00f402d8006001c7ae80290325007e00386b103e90026004801f005900d6003800f028100b600386b11f8d007e004800709c63d740c9844f0006049c00f82870316114c02e81a4803f171c00386ad0006007c084807702ee25346a383b5092a10ac0d48138803f171c24f85810b5a09940464009800e01447ae4007801e001c113824b0012000c078801f05d60e7c1b08349084204040f982290c96393c3a781cf0d51007e0078007044e007c11180f1049600240018035047e0d243ce8b8f15e201844018b0b0e121c5c123876b0a4e062402b8bf903e63d8483783ff0c961f44190802d01ee3c7c230845f16f500d60078007044e002400180b9020207cc15582290a4e01ac04d8c291036084404a821b06ca0b9410681d1072a2f9200fc007006a01bc01a80070012003c001804907360aac001804903e608a4007852704662c8c09583a503d2007c0ae4035800e0024001810103e6013417580351fb2091a01ac003020208cc09a8f3f025601940af4007800e0024010800f07ed0086001800f020233a200ac01500be282a00ac0890489001e227800700420024001839d208210248e5842f020200d400e80471126162c3f887ed00220c3c0a58014808f00240018021000e41048e581011e7e184c03a8079088603aa01ac003001e03cc2fe916d023a16a2018c0a70b52034c13f8c470f21001e22786f500420024338803500b6001c033803115ae011c031403194d6189c00789e51aea2634474895512ea00440184067920a27bc50688d700bf1fc43f681231bb1001e01a802100b6002402f88b914d6189431380091aea23a44aa80070472031202fc0031e92139c401405b806a00840048003073a10bc080806700be162c3f887ed061e0a84092805a80bf2834478844b1bfa2b5c4ba842100bd019e00480030202008406240358b5e0084004800300ce29ac30f80690102306401a40818a221d243758e9f0b6a142c0064069801e266c4f78f490f3a018448140678006029c004405f8e1226a4007899120ee393c65586a90cd2251c3a6403582120ed41d9815919e90086010844e804f1b647698dd8804300d4010800900be009a030c00f00d1009e2d787970012003c013806111ae236403385510165))) (q (ReplayFast.packedGroup 4 0x1ae43b98f3f001a02e400784fd01e5003e00780db00b245b2007c00309b60d6400b848322da011476880dc800f002c00180068013000c005800509b61ae400485010df60004001800b0012140416081010bf1002600180010582029c006400782020942002c0090006002c007877306d200143f680050016000c00085cd058205ac00787730e321cd4399800d00d600440278803000e1024250857f014236ac27940078016001c3b989751b92200c0fc84090e2e025c4a4864e802302e400b80b502ea05942878018801f000400182c10006003c280816b0016000c378400f8016000c0188250801b000c128800b8002000c276400980060ec2000c00300020024005800d099a004400984cf0c421a04001800f03121b642c2802f0ed634f2009c00300221b5c0018011001a002c000873f0312324c11a856b0256004c03e80030a3e136c360822902fe135c297869503d2005461c8482802b00ec2e885c3021607646c740138002002c39f818900221b642c28cd102a2057c01e801e8023000c00280a300020024005800d10361cfc05c801117ca10940e180f308b2054c3d98e490745004640d806b014208340d8843b0262075a006c0050006028c001800b00120034267862117ce0d6a006c00b0002012439f800d00da00fa006c0d50001) (q (ReplayFast.packedGroup 1 0x2c31680010006002c160800509b61ae40038501001a040437d40078016000c004877306d2000400580030582001426d80070886057c28f822900a6) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464817 : (runProg 6 (evenMask 217) (s2464817,get4 s2464817 0) p2464817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h51 h58 h61 h63 h64 h110 h112 h123 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2464817 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z870,Z4110,Z870,Z870⟩,Z1528,(R u112 (R u110 Z2358 110) 112)⟩,⟨⟨(R u7 Z296 7),Z3548,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1041,Z1696,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u27 Z484 27),Z3929,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1196,Z1866,Z2713⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4010,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1412,Z2049,(R u51 Z2819 51)⟩⟩,⟨⟨⟨Z35,Z3318,Z35,Z35⟩,⟨(R u27 Z900 27),Z4135,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u63 (R u27 Z1553 27) 63),(R u63 Z2394 63)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3663,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1077 6),Z1731,(R u51 Z2613 51)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3948,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 (R u27 Z1232 27) 57),Z1905,Z2757⟩,⟨⟨(R u71 Z720 71),Z4032,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1439,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3380,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z963,Z1621,(R u112 (R u110 Z2463 110) 112)⟩,⟨⟨(R u65 Z399 65),Z3817,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1120 7),Z1768,(R u51 Z2657 51)⟩,⟨⟨Z578,Z3970,Z578,Z578⟩,(R (R Z1320 u89 89) u122 122),Z1958,Z2781⟩,⟨⟨(R u112 Z772 112),Z4053,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1485,(R u123 Z2206 123),Z2904⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3446,(R u6 Z261 6),(R u6 Z261 6)⟩,Z999,(R u1 Z1644 1),(R u57 Z2493 57)⟩,⟨⟨Z451,Z3907,Z451,Z451⟩,(R u71 Z1156 71),(R (R Z1825 u44 44) u164 164),Z2689⟩,⟨⟨(R Z627 u69 69),Z3990,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1379 27),(R u71 Z2002 71),Z2801⟩,⟨⟨(R u65 Z821 65),Z4088,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1508,(R u112 Z2266 112),(R u123 Z3087 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3301,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z876,Z4116,Z876,Z876⟩,Z1534,(R u110 Z2362 110)⟩,⟨⟨(R u71 Z302 71),Z3602,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1051 u69 69),Z1705,Z2583⟩,⟨⟨Z504,Z3933,Z504,Z504⟩,Z1204,(R Z1876 u5 5),Z2729⟩,⟨⟨(R u7 Z691 7),Z4016,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1416,(R u57 Z2067 57),(R u63 (R u51 Z2824 51) 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3323,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u51 (R u27 Z907 27) 51),Z4148,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R (R Z1583 u91 91) u127 127),(R u63 Z2399 63)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3689,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1093 70),Z1742,(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨Z554,Z3954,Z554,Z554⟩,Z1275,(R u6 Z1921 6),Z2761⟩,⟨⟨(R u71 Z729 71),Z4037,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1453 u61 61) u157 157),(R u110 Z2154 110),Z2887⟩⟩,⟨⟨⟨Z163,Z3386,Z163,Z163⟩,(R Z976 u148 148),Z1628,(R u112 Z2470 112)⟩,⟨⟨Z424,Z3868,Z424,Z424⟩,(R u7 Z1127 7),Z1783,Z2661⟩,⟨⟨Z596,Z3974,Z596,Z596⟩,(R u27 Z1334 27),(R u7 Z1971 7),Z2785⟩,⟨⟨(R u112 Z781 112),Z4059,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1490,Z2252,Z2909⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3472,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1003,(R u1 Z1653 1),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z460,Z3913,Z460,Z460⟩,Z1172,Z1837,Z2693⟩,⟨⟨(R u6 Z641 6),Z3994,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1383 27),Z2011,Z2805⟩,⟨⟨Z845,Z4093,Z845,Z845⟩,Z1512,Z2273,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3305,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,Z4121,Z884,Z884⟩,(R u27 Z1540 27),(R u112 (R u110 Z2367 110) 112)⟩,⟨⟨(R u71 Z310 71),Z3633,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1063 6),Z1716,(R Z2590 u113 113)⟩,⟨⟨(R Z525 u91 91),Z3940,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1213,Z1886,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z700 7),Z4021,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1420,(R u57 Z2076 57),(R (R Z2854 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3351,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,Z4158,Z925,Z925⟩,(R (R Z1609 u64 64) u160 160),(R u112 Z2410 112)⟩,⟨⟨(R u1 Z373 1),Z3750,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1100 70),Z1746,(R u51 Z2649 51)⟩,⟨⟨Z565,Z3958,Z565,Z565⟩,(R (R Z1292 u58 58) u154 154),(R u110 (R u70 Z1940 70) 110),Z2766⟩,⟨⟨Z739,Z4043,Z739,Z739⟩,Z1468,Z2181,Z2891⟩⟩,⟨⟨⟨Z189,Z3415,Z189,Z189⟩,Z988,Z1633,(R u112 (R u110 Z2474 110) 112)⟩,⟨⟨Z433,Z3899,Z433,Z433⟩,(R u71 Z1142 71),(R Z1798 u115 115),Z2665⟩,⟨⟨(R Z605 u5 5),Z3980,(R Z605 u5 5),(R Z605 u5 5)⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u7 Z1977 7),Z2790⟩,⟨⟨(R u1 Z795 1),Z4078,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1494,(R u112 Z2256 112),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3495,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1025 u5 5),(R u1 Z1659 1),Z2541⟩,⟨⟨Z469,Z3917,Z469,Z469⟩,Z1181,Z1846,(R Z2697 u115 115)⟩,⟨⟨(R u70 Z661 70),Z3998,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1387,(R Z2033 u48 48),Z2809⟩,⟨⟨Z850,Z4099,Z850,Z850⟩,Z1517,(R (R (R Z2300 u46 46) u61 61) u173 173),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u112 Z3309 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z894,Z4128,Z894,Z894⟩,(R u63 (R u27 Z1547 27) 63),(R u110 Z2372 110)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3644,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1071 6),Z1724,(R u51 Z2601 51)⟩,⟨⟨Z530,Z3944,Z530,Z530⟩,(R u57 Z1225 57),Z1895,Z2753⟩,⟨⟨(R u7 Z706 7),Z4027,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1425 u91 91),(R u57 Z2083 57),Z2860⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3373,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z951,Z4163,Z951,Z951⟩,Z1614,Z2419⟩,⟨⟨(R u1 Z383 1),Z3757,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1110,(R u51 Z1752 51),(R u51 Z2653 51)⟩,⟨⟨Z574,Z3962,Z574,Z574⟩,Z1309,(R u70 Z1947 70),Z2771⟩,⟨⟨(R Z763 u48 48),Z4049,(R Z763 u48 48),(R Z763 u48 48)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2898⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3427,(R u6 Z257 6),(R u6 Z257 6)⟩,Z993,Z1637,(R u112 Z2480 112)⟩,⟨⟨Z442,Z3903,Z442,Z442⟩,(R u71 Z1150 71),(R (R Z1820 u44 44) u164 164),Z2685⟩,⟨⟨Z616,Z3984,Z616,Z616⟩,Z1375,(R u71 Z1994 71),Z2794⟩,⟨⟨(R u1 Z804 1),Z4083,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1500,(R u112 Z2262 112),(R (R u123 (R (R Z3050 u91 91) u115 115) 123) u127 127)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3524,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1034,(R u65 Z1679 65),Z2553⟩,⟨⟨(R u27 Z477 27),Z3921,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1189,Z1850,Z2704⟩,⟨⟨(R u70 Z670 70),Z4006,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1391,(R u112 Z2042 112),(R u63 Z2814 63)⟩,⟨⟨Z860,Z4104,Z860,Z860⟩,Z1522,(R u110 Z2311 110),(R u110 Z3200 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z872,Z4111,Z872,Z872⟩,Z1531,(R u112 (R u110 Z2359 110) 112)⟩,⟨⟨(R u7 Z297 7),Z3550,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1043,Z1698,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u27 Z490 27),Z3930,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1198,Z1869,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4011,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1413,(R u112 Z2051 112),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3319,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u51 Z902 51),Z4136,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1562,Z2395⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3665,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1086 70),Z1733,(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3951,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 Z1234 57),(R u6 Z1912 6),Z2758⟩,⟨⟨(R u71 Z723 71),Z4034,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1440,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3382,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z972 u148 148),Z1622,(R u112 (R u110 Z2464 110) 112)⟩,⟨⟨(R u65 Z405 65),Z3823,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1122 7),Z1773,Z2658⟩,⟨⟨Z579,Z3971,Z579,Z579⟩,(R Z1321 u122 122),(R u7 Z1965 7),Z2782⟩,⟨⟨(R u112 Z775 112),Z4054,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1486,(R Z2218 u105 105),Z2906⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3469,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1000,(R u1 Z1647 1),(R u57 Z2496 57)⟩,⟨⟨Z453,Z3908,Z453,Z453⟩,Z1158,Z1828,Z2690⟩,⟨⟨(R Z628 u69 69),Z3991,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1380 27),(R u71 Z2003 71),Z2802⟩,⟨⟨(R u65 Z824 65),Z4090,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1509,(R u112 Z2267 112),(R u123 Z3088 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u112 Z3302 112),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z878,Z4118,Z878,Z878⟩,(R u27 Z1535 27),(R u110 Z2363 110)⟩,⟨⟨(R u71 Z303 71),Z3603,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1053 u69 69),Z1707,Z2586⟩,⟨⟨Z507,Z3934,Z507,Z507⟩,Z1207,Z1879,Z2736⟩,⟨⟨(R u7 Z694 7),Z4018,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1417,(R u57 Z2070 57),Z2835⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3324,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u51 Z911 51),Z4149,(R u51 Z911 51),(R u51 Z911 51)⟩,(R (R Z1585 u91 91) u127 127),(R u63 Z2401 63)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3690,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1095 70),Z1743,(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨Z555,Z3955,Z555,Z555⟩,Z1277,(R u6 Z1924 6),Z2762⟩,⟨⟨(R u71 Z730 71),Z4038,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1454 u61 61) u157 157),(R u110 Z2161 110),Z2888⟩⟩,⟨⟨⟨Z164,Z3388,Z164,Z164⟩,(R Z977 u148 148),Z1629,(R u112 Z2471 112)⟩,⟨⟨Z425,Z3895,Z425,Z425⟩,(R u7 Z1129 7),(R Z1795 u115 115),Z2662⟩,⟨⟨Z599,Z3975,Z599,Z599⟩,(R u27 Z1336 27),(R u7 Z1973 7),Z2786⟩,⟨⟨(R u112 Z784 112),Z4060,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1491,Z2253,Z2910⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3488,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1004,(R u1 Z1655 1),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z463,Z3914,Z463,Z463⟩,Z1174,Z1839,(R Z2694 u115 115)⟩,⟨⟨(R u6 Z644 6),Z3995,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1384 27),Z2014,Z2806⟩,⟨⟨Z846,Z4095,Z846,Z846⟩,Z1513,Z2276,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u112 Z3306 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z886,Z4123,Z886,Z886⟩,(R u63 (R u27 Z1541 27) 63),(R u112 (R u110 Z2368 110) 112)⟩,⟨⟨(R u71 Z311 71),Z3635,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1065 6),Z1720,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z526 u91 91),Z3941,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1214,Z1889,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z701 7),Z4022,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1421,(R u57 Z2078 57),(R (R Z2857 u115 115) u127 127)⟩⟩,⟨⟨⟨Z88,Z3352,Z88,Z88⟩,⟨(R (R Z948 u91 91) u115 115),Z4159,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R (R Z1610 u64 64) u160 160),(R u112 Z2412 112)⟩,⟨⟨(R u1 Z376 1),Z3752,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1102 70),Z1748,(R u51 Z2650 51)⟩,⟨⟨Z567,Z3959,Z567,Z567⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1941 70),Z2767⟩,⟨⟨Z745,Z4044,Z745,Z745⟩,(R (R Z1476 u89 89) u125 125),Z2183,Z2892⟩⟩,⟨⟨⟨Z190,Z3417,Z190,Z190⟩,Z989,Z1634,(R u112 (R u110 Z2475 110) 112)⟩,⟨⟨Z434,Z3900,Z434,Z434⟩,(R u71 Z1144 71),Z1799,Z2666⟩,⟨⟨Z609,Z3981,Z609,Z609⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u7 Z1978 7),Z2791⟩,⟨⟨(R u1 Z798 1),Z4079,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1496,Z2258,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3517,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1027 u5 5),(R Z1661 u161 161),Z2547⟩,⟨⟨Z472,Z3918,Z472,Z472⟩,Z1184,Z1847,(R Z2698 u115 115)⟩,⟨⟨(R u70 Z664 70),Z4001,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1388,(R Z2035 u48 48),(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨Z854,Z4100,Z854,Z854⟩,Z1518,(R (R (R Z2301 u46 46) u61 61) u173 173),(R (R (R (R Z3183 u46 46) u58 58) u61 61) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u112 Z3310 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,Z4129,Z895,Z895⟩,(R u63 Z1549 63),(R u110 Z2374 110)⟩,⟨⟨Z315,Z3645,Z315,Z315⟩,(R u6 Z1073 6),Z1725,(R u51 Z2606 51)⟩,⟨⟨Z532,Z3945,Z532,Z532⟩,(R u57 Z1226 57),(R Z1900 u69 69),Z2754⟩,⟨⟨(R Z709 u143 143),Z4028,(R Z709 u143 143),(R Z709 u143 143)⟩,(R Z1426 u91 91),Z2117,Z2871⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3375,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z952,Z4165,Z952,Z952⟩,Z1618,Z2421⟩,⟨⟨(R u1 Z385 1),Z3810,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1113 7),(R u51 Z1754 51),(R u51 Z2654 51)⟩,⟨⟨Z575,Z3965,Z575,Z575⟩,(R (R Z1317 u89 89) u122 122),(R u110 (R u70 Z1949 70) 110),Z2776⟩,⟨⟨Z768,Z4050,Z768,Z768⟩,(R (R Z1480 u89 89) u125 125),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2901⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3441,(R u6 Z258 6),(R u6 Z258 6)⟩,Z994,Z1638,(R u112 Z2481 112)⟩,⟨⟨Z443,Z3904,Z443,Z443⟩,(R u71 Z1152 71),(R (R Z1821 u44 44) u164 164),Z2686⟩,⟨⟨Z618,Z3987,Z618,Z618⟩,(R u27 Z1376 27),(R u71 Z1997 71),Z2796⟩,⟨⟨(R u1 Z806 1),Z4085,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1502,Z2263,Z3052⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3545,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1035,(R (R Z1687 u105 105) u113 113),Z2554⟩,⟨⟨Z478,Z3922,Z478,Z478⟩,Z1191,Z1851,Z2706⟩,⟨⟨(R u70 Z673 70),Z4007,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1393,Z2043,(R u63 Z2815 63)⟩,⟨⟨Z863,Z4106,Z863,Z863⟩,Z1523,(R (R Z2328 u105 105) u125 125),(R u110 Z3204 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,Z4113,Z873,Z873⟩,Z1532,(R u110 Z2360 110)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3598,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1045,Z1701,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u27 Z493 27),Z3931,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1200,(R Z1874 u5 5),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z686,Z4012,Z686,Z686⟩,Z1414,(R u112 Z2054 112),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3320,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z903 27),Z4137,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1563,(R u63 Z2396 63)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3668,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1089 70),Z1736,(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3952,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 Z1235 57),(R u6 Z1915 6),Z2759⟩,⟨⟨(R u71 Z726 71),Z4035,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1450 u61 61) u157 157),(R (R (R Z2142 u46 46) u58 58) u170 170),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨Z161,Z3384,Z161,Z161⟩,(R Z973 u148 148),Z1624,(R u112 (R u110 Z2465 110) 112)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3854,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1124 7),Z1774,Z2659⟩,⟨⟨Z580,Z3972,Z580,Z580⟩,(R u27 Z1327 27),(R u7 Z1967 7),Z2783⟩,⟨⟨Z777,Z4056,Z777,Z777⟩,Z1487,(R u112 Z2250 112),Z2907⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3470,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1001,(R u1 Z1649 1),(R u57 Z2497 57)⟩,⟨⟨Z457,Z3911,Z457,Z457⟩,Z1163,Z1829,Z2691⟩,⟨⟨Z633,Z3992,Z633,Z633⟩,(R u27 Z1381 27),(R u71 Z2004 71),Z2803⟩,⟨⟨(R u65 Z830 65),Z4091,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1510,(R u112 Z2268 112),Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3303,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z880,Z4119,Z880,Z880⟩,(R u63 Z1538 63),(R u110 Z2365 110)⟩,⟨⟨(R u71 Z308 71),Z3613,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1056 u69 69),Z1710,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z521 u91 91),Z3935,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1210,Z1881,Z2742⟩,⟨⟨(R u7 Z695 7),Z4019,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1418,(R u57 Z2072 57),Z2836⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3327,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u51 (R u27 Z913 27) 51),Z4150,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R (R Z1586 u91 91) u127 127),(R Z2404 u48 48)⟩,⟨⟨Z368,Z3691,Z368,Z368⟩,(R u70 Z1097 70),Z1744,Z2647⟩,⟨⟨Z556,Z3956,Z556,Z556⟩,Z1286,(R u70 Z1935 70),Z2764⟩,⟨⟨(R u71 Z732 71),Z4039,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1456,(R (R Z2167 u105 105) u122 122),Z2889⟩⟩,⟨⟨⟨Z187,Z3390,Z187,Z187⟩,Z978,Z1630,(R u112 (R u110 Z2472 110) 112)⟩,⟨⟨Z428,Z3896,Z428,Z428⟩,(R u7 Z1130 7),(R Z1796 u115 115),Z2663⟩,⟨⟨(R Z601 u5 5),Z3976,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1339 27),(R u7 Z1974 7),Z2787⟩,⟨⟨Z786,Z4061,Z786,Z786⟩,Z1492,(R u112 Z2254 112),Z2911⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3489,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1019,(R u1 Z1656 1),(R u57 Z2505 57)⟩,⟨⟨Z466,Z3915,Z466,Z466⟩,Z1176,Z1841,(R Z2695 u115 115)⟩,⟨⟨(R u6 Z647 6),Z3996,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1385 27),Z2017,(R u51 Z2807 51)⟩,⟨⟨Z847,Z4097,Z847,Z847⟩,Z1514,(R (R (R Z2297 u46 46) u61 61) u173 173),(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u112 Z3307 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z889,Z4125,Z889,Z889⟩,(R u63 Z1543 63),(R u112 (R u110 Z2369 110) 112)⟩,⟨⟨(R u71 Z312 71),Z3639,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1067 6),Z1721,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z527,Z3942,Z527,Z527⟩,(R u57 (R u27 Z1220 27) 57),Z1890,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z703 7),Z4023,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1422 u91 91),(R u57 Z2080 57),(R (R Z2858 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3353,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z949 u91 91) u115 115),Z4160,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R (R Z1612 u64 64) u160 160),(R u112 Z2413 112)⟩,⟨⟨(R u1 Z377 1),Z3754,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1103 70),(R u51 Z1749 51),(R u51 Z2651 51)⟩,⟨⟨Z569,Z3960,Z569,Z569⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1944 70),Z2768⟩,⟨⟨Z751,Z4045,Z751,Z751⟩,(R (R Z1477 u89 89) u125 125),Z2185,Z2896⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3424,(R u6 Z255 6),(R u6 Z255 6)⟩,Z990,Z1635,(R u112 (R u110 Z2476 110) 112)⟩,⟨⟨Z437,Z3901,Z437,Z437⟩,(R u71 Z1146 71),Z1800,Z2667⟩,⟨⟨Z612,Z3982,Z612,Z612⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u71 Z1988 71),Z2792⟩,⟨⟨(R u1 Z800 1),Z4080,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1497,(R u112 Z2260 112),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3519,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1028 u5 5),(R u65 Z1670 65),Z2548⟩,⟨⟨Z473,Z3919,Z473,Z473⟩,Z1186,Z1848,Z2700⟩,⟨⟨(R u70 Z667 70),Z4002,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1389,Z2038,(R u51 Z2812 51)⟩,⟨⟨Z856,Z4102,Z856,Z856⟩,Z1519,(R u110 Z2304 110),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3312 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z896,Z4130,Z896,Z896⟩,(R u63 Z1550 63),(R u110 Z2380 110)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3651,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1074 6),Z1727,(R u51 Z2607 51)⟩,⟨⟨Z533,Z3946,Z533,Z533⟩,(R u57 (R u27 Z1229 27) 57),(R Z1901 u69 69),Z2755⟩,⟨⟨(R u71 Z714 71),Z4029,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1428,Z2126,Z2875⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3376,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z953,Z1619,(R Z2434 u127 127)⟩,⟨⟨(R Z391 u137 137),Z3813,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1116 7),(R u51 Z1760 51),(R u51 Z2655 51)⟩,⟨⟨Z576,Z3966,Z576,Z576⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1950 70),Z2777⟩,⟨⟨(R u112 Z769 112),Z4051,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1481,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2902⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3443,(R u6 Z259 6),(R u6 Z259 6)⟩,Z996,Z1639,(R u112 Z2486 112)⟩,⟨⟨Z448,Z3905,Z448,Z448⟩,(R u71 Z1153 71),(R (R Z1823 u44 44) u164 164),Z2687⟩,⟨⟨Z622,Z3988,Z622,Z622⟩,(R u27 Z1377 27),(R u71 Z1999 71),Z2797⟩,⟨⟨(R u1 Z808 1),Z4086,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1505,Z2264,(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3546,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1037,Z1693,Z2560⟩,⟨⟨(R u27 Z480 27),Z3925,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1193,Z1852,Z2707⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4008,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1394,(R u112 Z2045 112),(R u63 (R u51 Z2817 51) 63)⟩,⟨⟨Z866,Z4108,Z866,Z866⟩,Z1525,(R u112 (R u110 Z2356 110) 112),(R (R Z3206 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,Z4114,Z875,Z875⟩,Z1533,(R u110 Z2361 110)⟩,⟨⟨(R u71 Z301 71),Z3599,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1048,Z1704,Z2579⟩,⟨⟨Z496,Z3932,Z496,Z496⟩,Z1202,(R Z1875 u5 5),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u7 Z688 7),Z4015,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1415,Z2060,(R u63 (R u51 Z2823 51) 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3321,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u51 Z905 51),Z4138,(R u51 Z905 51),(R u51 Z905 51)⟩,(R (R Z1582 u91 91) u127 127),(R u63 Z2398 63)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3670,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1091 70),Z1741,(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3953,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1269,(R u6 Z1918 6),Z2760⟩,⟨⟨(R u71 Z727 71),Z4036,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z2886⟩⟩,⟨⟨⟨Z162,Z3385,Z162,Z162⟩,(R Z975 u148 148),Z1626,(R u112 Z2466 112)⟩,⟨⟨Z421,Z3866,Z421,Z421⟩,(R u7 Z1126 7),Z1777,Z2660⟩,⟨⟨Z590,Z3973,Z590,Z590⟩,(R u27 Z1333 27),(R u7 Z1968 7),Z2784⟩,⟨⟨(R u112 Z778 112),Z4058,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1488,Z2251,Z2908⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3471,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1002,(R u1 Z1650 1),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z459,Z3912,Z459,Z459⟩,Z1168,Z1836,Z2692⟩,⟨⟨(R u6 Z638 6),Z3993,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1382 27),Z2005,Z2804⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4092,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1511,Z2269,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u112 Z3304 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,Z4120,Z882,Z882⟩,(R u27 Z1539 27),(R u112 (R u110 Z2366 110) 112)⟩,⟨⟨(R u71 Z309 71),Z3632,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1057,Z1715,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z524 u91 91),Z3936,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1212,Z1884,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z697 7),Z4020,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1419,(R u57 Z2074 57),(R (R Z2853 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3328,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u51 (R u27 Z916 27) 51),Z4151,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1587,(R u112 Z2409 112)⟩,⟨⟨(R u1 Z370 1),Z3696,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1099 70),Z1745,(R u51 Z2648 51)⟩,⟨⟨Z559,Z3957,Z559,Z559⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1938 70),Z2765⟩,⟨⟨Z735,Z4041,Z735,Z735⟩,Z1457,Z2170,Z2890⟩⟩,⟨⟨⟨Z188,Z3413,Z188,Z188⟩,Z984,Z1631,(R u112 (R u110 Z2473 110) 112)⟩,⟨⟨Z431,Z3897,Z431,Z431⟩,(R u71 Z1139 71),(R Z1797 u115 115),Z2664⟩,⟨⟨(R Z602 u5 5),Z3979,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u7 Z1976 7),Z2788⟩,⟨⟨Z792,Z4077,Z792,Z792⟩,Z1493,(R u112 Z2255 112),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3491,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1022,(R u1 Z1658 1),(R u57 Z2506 57)⟩,⟨⟨Z468,Z3916,Z468,Z468⟩,Z1178,Z1844,(R Z2696 u115 115)⟩,⟨⟨(R u6 Z650 6),Z3997,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1386,Z2023,(R u63 Z2808 63)⟩,⟨⟨Z849,Z4098,Z849,Z849⟩,Z1516,(R (R (R Z2299 u46 46) u61 61) u173 173),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3308,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z892,Z4127,Z892,Z892⟩,(R u63 Z1544 63),(R u112 (R u110 Z2371 110) 112)⟩,⟨⟨(R u71 Z313 71),Z3641,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1069 6),Z1722,(R u51 Z2598 51)⟩,⟨⟨Z528,Z3943,Z528,Z528⟩,(R u57 Z1223 57),Z1892,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z704 7),Z4025,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1423 u91 91),(R u57 Z2081 57),Z2859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3372,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z950 u91 91) u115 115),Z4162,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R (R Z1613 u64 64) u160 160),(R u112 Z2415 112)⟩,⟨⟨(R u1 Z379 1),Z3756,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1105,Z1751,(R u51 Z2652 51)⟩,⟨⟨Z570,Z3961,Z570,Z570⟩,(R (R Z1295 u58 58) u154 154),(R u110 (R u70 Z1946 70) 110),Z2770⟩,⟨⟨(R Z761 u48 48),Z4046,(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1478 u125 125),Z2188,Z2897⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3425,(R u6 Z256 6),(R u6 Z256 6)⟩,Z992,Z1636,(R u112 Z2479 112)⟩,⟨⟨Z440,Z3902,Z440,Z440⟩,(R u71 Z1148 71),Z1812,Z2684⟩,⟨⟨Z613,Z3983,Z613,Z613⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u71 Z1993 71),Z2793⟩,⟨⟨(R u1 Z802 1),Z4081,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1499,(R u112 Z2261 112),(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3522,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1032,(R u65 Z1673 65),Z2551⟩,⟨⟨Z474,Z3920,Z474,Z474⟩,Z1187,Z1849,Z2703⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4005,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1390,(R u112 Z2039 112),(R u51 Z2813 51)⟩,⟨⟨Z858,Z4103,Z858,Z858⟩,Z1520,(R u110 Z2306 110),(R u110 Z3198 110)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3317,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z4133,Z898,Z898⟩,(R u63 (R u27 Z1552 27) 63),Z2382⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3661,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1076 6),Z1730,(R u51 Z2610 51)⟩,⟨⟨Z538,Z3947,Z538,Z538⟩,(R u57 (R u27 Z1231 27) 57),(R Z1902 u69 69),Z2756⟩,⟨⟨(R u71 Z717 71),Z4030,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1430,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3378,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z957,Z1620,(R u112 (R u110 Z2462 110) 112)⟩,⟨⟨(R u65 Z396 65),Z3816,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1118 7),(R u51 Z1763 51),(R u51 Z2656 51)⟩,⟨⟨Z577,Z3969,Z577,Z577⟩,(R (R Z1319 u89 89) u122 122),(R u110 (R u70 Z1951 70) 110),Z2780⟩,⟨⟨Z771,Z4052,Z771,Z771⟩,Z1482,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2903⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3445,(R u6 Z260 6),(R u6 Z260 6)⟩,Z998,Z1640,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z450,Z3906,Z450,Z450⟩,(R u71 Z1155 71),(R (R Z1824 u44 44) u164 164),Z2688⟩,⟨⟨Z625,Z3989,Z625,Z625⟩,(R u27 Z1378 27),(R u71 Z2000 71),Z2800⟩,⟨⟨(R Z814 u145 145),Z4087,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1506,Z2265,(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3547,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1039,Z1695,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z481,Z3926,Z481,Z481⟩,Z1194,Z1860,Z2712⟩,⟨⟨(R u70 Z676 70),Z4009,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1395,(R u112 Z2048 112),(R u51 Z2818 51)⟩,⟨⟨Z868,Z4109,Z868,Z868⟩,Z1526,(R u112 (R u110 Z2357 110) 112),(R u63 Z3231 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464817 ok2464817)
