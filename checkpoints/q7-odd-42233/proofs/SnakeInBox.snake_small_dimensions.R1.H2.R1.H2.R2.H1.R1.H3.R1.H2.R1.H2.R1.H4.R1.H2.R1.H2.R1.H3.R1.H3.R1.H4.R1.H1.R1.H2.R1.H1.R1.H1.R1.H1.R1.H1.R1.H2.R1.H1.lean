import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1850364 : Store4 := (node (node (node (node (node (lf 286739) (lf 140750441808032) (lf 62129722712109) (lf 1089642)) (node (lf 29138736029715) (lf 120410416439491) (lf 2039929) (lf 125356405981236)) (node (lf 15235113123) (lf 119311307530437) (lf 3211535) (lf 15235113123)) (node (lf 62126769446953) (lf 14967070879) (lf 3424613) (lf 62126769446953))) (node (node (lf 1351813) (lf 55531042021443) (lf 132507057823917) (lf 16107044871)) (node (lf 7822230220957683957892) (lf 1695823) (lf 208915598884972) (lf 13422641224)) (node (lf 125906229469349) (lf 122610110882003) (lf 3522857) (lf 125906229469349)) (node (lf 103915996881045) (lf 811043) (lf 3375473) (lf 103915996881045))) (node (node (lf 1286277) (lf 8412670172895966150788) (lf 131957436039342) (lf 15301640209)) (node (lf 14698127515) (lf 5436448841) (lf 17249050865) (lf 131956697071716)) (node (lf 1400875) (lf 1117012018962530456) (lf 3227973) (lf 1400875)) (node (lf 12684976283) (lf 1062977070778040484) (lf 3506553) (lf 12684976283))) (node (node (lf 1187857) (lf 1477224663142154308) (lf 9445818464106941382832) (lf 136349643374616)) (node (lf 1826975) (lf 5839151123) (lf 3416479) (lf 1826975)) (node (lf 15906218149) (lf 999919527894007962) (lf 3490133) (lf 15906218149)) (node (lf 16980123837) (lf 132506789159081) (lf 10201636888) (lf 16980123837)))) (node (node (node (lf 1597573) (lf 6644342851) (lf 68726792478797) (lf 16644087928)) (node (lf 46731190542357) (lf 5436448837) (lf 206716307161144) (lf 138550545711156)) (node (lf 55528894275619) (lf 119311307415701) (lf 3408153) (lf 55528894275619)) (node (lf 132504104607919) (lf 23623090256) (lf 3359079) (lf 132504104607919))) (node (node (lf 1122313) (lf 97926681079912863791333380) (lf 139104127590573) (lf 10201735192)) (node (lf 1761427) (lf 7449862223) (lf 208915598770236) (lf 117661971955796)) (node (lf 11745435811) (lf 119311441764553) (lf 3391797) (lf 11745435811)) (node (lf 12148048020) (lf 1876069) (lf 3482023) (lf 12148048020))) (node (node (lf 1679517) (lf 5839069255) (lf 1657386792662171728) (lf 16107044881)) (node (lf 4093911069) (lf 132505178595529) (lf 17248952513) (lf 16643981418)) (node (lf 11745452195) (lf 12765696389844703002650) (lf 3424585) (lf 11745452195)) (node (lf 12617859226) (lf 1612353545167454278) (lf 3375485) (lf 12617859226))) (node (node (lf 663569) (lf 128106595147973) (lf 1007715) (lf 109962437656616)) (node (lf 2214830105) (lf 14295916691) (lf 3547567) (lf 2214830105)) (node (lf 3288719403) (lf 139103053766861) (lf 3473751) (lf 3288719403)) (node (lf 16980091053) (lf 1080992018976014504) (lf 12885426181) (lf 16980091053)))) (node (node (node (lf 106663500726404) (lf 15235326147) (lf 62129722662957) (lf 10200743943)) (node (lf 83418980732527781374738436) (lf 14832738507) (lf 17181909224) (lf 125357211287616)) (node (lf 55528894341157) (lf 972894631594852500) (lf 3522841) (lf 55528894341157)) (node (lf 3557187603) (lf 23622975520) (lf 3506535) (lf 3557187603))) (node (node (lf 79791760605864921497911300) (lf 125908377182403) (lf 1135039063399170220) (lf 12885426193)) (node (lf 1261038684137005076) (lf 14966972619) (lf 140754468700348) (lf 136353669906516)) (node (lf 11678318754) (lf 119311441666201) (lf 3522869) (lf 11678318754)) (node (lf 66524816023605) (lf 1603340847750348836) (lf 3391859) (lf 66524816023605))) (node (node (lf 9961593105864873607174) (lf 118211393167559) (lf 132507192107241) (lf 16912449553)) (node (lf 14832345243) (lf 1080978823360086160) (lf 1157563659344281792) (lf 138555109113976)) (node (lf 7315267629) (lf 121510733373595) (lf 3342667) (lf 7315267629)) (node (lf 35738221977629) (lf 136905372803301) (lf 3473789) (lf 35738221977629))) (node (node (lf 1712273) (lf 7969930299079227113608) (lf 811059) (lf 11275157544)) (node (lf 725166411895472272) (lf 14698569923) (lf 3227913) (lf 725166411895472272)) (node (lf 1450159) (lf 1135028616763637916) (lf 3318163) (lf 1450159)) (node (lf 139100905971869) (lf 109412288176133265261609002) (lf 14227767301) (lf 139100905971869)))) (node (node (node (lf 303109) (lf 15235375299) (lf 68726792429613) (lf 14227767303)) (node (lf 117110136316053) (lf 14832738501) (lf 8389615723) (lf 138551351017536)) (node (lf 125905692565667) (lf 12618104422856248672326) (lf 3178785) (lf 125905692565667)) (node (lf 11363464596172608782372) (lf 6778806339) (lf 3441003) (lf 11363464596172608782372))) (node (node (lf 9887797121271134814212) (lf 125908377247941) (lf 7584210991) (lf 14228267092)) (node (lf 14563942553) (lf 8781650092566125297862) (lf 2097390) (lf 131955757547606)) (node (lf 1333096279248805896) (lf 136903762026649) (lf 3506497) (lf 1333096279248805896)) (node (lf 35737953443865) (lf 130307497681093) (lf 3408249) (lf 35737953443865))) (node (node (lf 1433759) (lf 117661570228418) (lf 141303419314385) (lf 116558433779736)) (node (lf 1302559) (lf 5704933443) (lf 3219847) (lf 1302559)) (node (lf 12684992683) (lf 999920078253867210) (lf 3375445) (lf 12684992683)) (node (lf 68723570810909) (lf 136904835899561) (lf 1089543) (lf 68723570810909))) (node (node (lf 14161191059) (lf 1663051) (lf 1851602) (lf 105565196386356)) (node (lf 11476967587) (lf 186922681647124) (lf 3260685) (lf 11476967587)) (node (lf 1450033) (lf 6376054863) (lf 3490145) (lf 1450033)) (node (lf 11806208974138999439392) (lf 1941613) (lf 14630821978) (lf 11806208974138999439392))))) (node (node (node (node (lf 9518817198302440767492) (lf 1153027620096835744) (lf 68726792478821) (lf 16107044869)) (node (lf 46730922074131) (lf 113263389532354) (lf 25233924214) (lf 12080463924)) (node (lf 1351717) (lf 119311307530389) (lf 3326223) (lf 1351717)) (node (lf 91882494582086001678942224) (lf 14967038159) (lf 3457381) (lf 91882494582086001678942224))) (node (node (lf 1613957) (lf 55531042054213) (lf 139104396091597) (lf 16643981319)) (node (lf 1253523) (lf 5302214727) (lf 1711436586065690684) (lf 131954818023496)) (node (lf 125906229502117) (lf 14967054551) (lf 3195179) (lf 125906229502117)) (node (lf 103366241058964) (lf 15369789635) (lf 3408241) (lf 103366241058964))) (node (node (lf 1417349) (lf 8412670172896167501956) (lf 1974385) (lf 15302008932)) (node (lf 14698143899) (lf 7583965261) (lf 17249050817) (lf 136354743648356)) (node (lf 1342097980676988962) (lf 1117012018962432152) (lf 3342661) (lf 1342097980676988962)) (node (lf 1540266) (lf 1044961022799544484) (lf 3539321) (lf 1540266))) (node (node (lf 139273) (lf 1477220814650114056) (lf 9445818463007429755056) (lf 138548666662936)) (node (lf 1318945) (lf 14430150867) (lf 3449251) (lf 1318945)) (node (lf 15906349229) (lf 121510733455565) (lf 3359063) (lf 15906349229)) (node (lf 12685058221) (lf 136904835670185) (lf 11275378728) (lf 12685058221)))) (node (node (node (lf 1335443) (lf 13356277955) (lf 68726792478765) (lf 16912449541)) (node (lf 46732801155093) (lf 7315529805) (lf 25233924152) (lf 109964048269376)) (node (lf 29140078370853) (lf 121510330671253) (lf 3424537) (lf 29140078370853)) (node (lf 132504104607913) (lf 193520355377184) (lf 3408231) (lf 132504104607913))) (node (node (lf 40134926082057) (lf 117111478853827) (lf 1135039063399366860) (lf 11275477032)) (node (lf 1761439) (lf 14966989007) (lf 141304224522429) (lf 125358553464916)) (node (lf 1384611) (lf 136903762043093) (lf 3424565) (lf 1384611)) (node (lf 103366241058964) (lf 1603340847750594628) (lf 3506545) (lf 103366241058964))) (node (node (lf 1679533) (lf 5839052867) (lf 1657386792662171696) (lf 16107315312)) (node (lf 10478020867438799962132) (lf 132505178579145) (lf 141304224751857) (lf 16912449642)) (node (lf 95669055742114) (lf 122610379350227) (lf 3457353) (lf 95669055742114)) (node (lf 1392794) (lf 196820501119074) (lf 3391869) (lf 1392794))) (node (node (lf 1187977) (lf 128107668906181) (lf 1007699) (lf 116559507521576)) (node (lf 4362346525) (lf 14698602707) (lf 3383707) (lf 4362346525)) (node (lf 4228259887) (lf 139103053766813) (lf 3490135) (lf 4228259887)) (node (lf 16980091037) (lf 1117020815994978472) (lf 12885991488) (lf 16980091037)))) (node (node (node (lf 1089541) (lf 13624729795) (lf 68727060930637) (lf 12080021511)) (node (lf 117108257235091) (lf 15906480331) (lf 17181909208) (lf 12885770304)) (node (lf 88253503491431971867082756) (lf 990909030104334484) (lf 3195163) (lf 88253503491431971867082756)) (node (lf 1482805) (lf 1859683) (lf 3539303) (lf 1482805))) (node (node (lf 110512261243017) (lf 117111747322053) (lf 1135037413527748780) (lf 12886089792)) (node (lf 1261038684137005064) (lf 16040714443) (lf 139104060407996) (lf 138552693194836)) (node (lf 1384489) (lf 136903762043033) (lf 3350935) (lf 1384489)) (node (lf 31339638497305) (lf 130307766132963) (lf 3424627) (lf 31339638497305))) (node (node (lf 1302673) (lf 118211393151171) (lf 141303419363565) (lf 16912621692)) (node (lf 12684861589) (lf 1728595) (lf 3162371) (lf 12684861589)) (node (lf 7315234853) (lf 122610245066955) (lf 3178833) (lf 7315234853)) (node (lf 68723839311925) (lf 132506789388489) (lf 3506557) (lf 68723839311925))) (node (node (lf 1812111379) (lf 8560226109437932765320) (lf 679987) (lf 131952670539816)) (node (lf 864779649745649808) (lf 14698569875) (lf 3178765) (lf 864779649745649808)) (node (lf 1433771) (lf 1135028616360984732) (lf 3375457) (lf 1433771)) (node (lf 9298023808193998979228) (lf 109411845445267746617638954) (lf 14228168788) (lf 9298023808193998979228)))) (node (node (node (lf 565253) (lf 8338874188302428700867) (lf 110016382146554406048989228) (lf 14362001415)) (node (lf 117110136348821) (lf 15906480325) (lf 8389615707) (lf 116561655005256)) (node (lf 125906229436579) (lf 1540295950055694418) (lf 3326245) (lf 125906229436579)) (node (lf 11363464596172608782356) (lf 6778806307) (lf 3457387) (lf 11363464596172608782356))) (node (node (lf 1286289) (lf 7822338331541218279556) (lf 7449960495) (lf 14362001425)) (node (lf 972865490711117960) (lf 1712209) (lf 2097374) (lf 136353804124246)) (node (lf 10920724719606218129416) (lf 136903761928345) (lf 3522881) (lf 10920724719606218129416)) (node (lf 66524816023593) (lf 130307766132933) (lf 3424633) (lf 66524816023593))) (node (node (lf 1695903) (lf 1646665) (lf 9445818464107210014896) (lf 117657945423896)) (node (lf 1319071) (lf 5704933395) (lf 3227907) (lf 1319071)) (node (lf 15906218155) (lf 999920078253867162) (lf 3391829) (lf 15906218155)) (node (lf 12953559221) (lf 128108474212521) (lf 1187845) (lf 12953559221))) (node (node (lf 1269907) (lf 12175256455500821782594) (lf 991351) (lf 109963242962996)) (node (lf 15235063971) (lf 1531270608053633044) (lf 3293453) (lf 15235063971)) (node (lf 62125695688745) (lf 6376054815) (lf 3514795) (lf 62125695688745)) (node (lf 106115489988768) (lf 62129722712165) (lf 15301640197) (lf 106115489988768))))) (node (node (node (node (lf 1204357) (lf 4765294659) (lf 59930565189709) (lf 16107217008)) (node (lf 46732801122323) (lf 1679437) (lf 206716307161144) (lf 131953475846196)) (node (lf 29139809902627) (lf 121510599237829) (lf 3227925) (lf 29139809902627)) (node (lf 106114751783085) (lf 14967038111) (lf 3506533) (lf 106114751783085))) (node (node (lf 73735) (lf 55531042086981) (lf 139104396091565) (lf 16912449543)) (node (lf 1302681) (lf 6375989323) (lf 208915598884924) (lf 136352864600136)) (node (lf 6641602578041397330052) (lf 14967038151) (lf 3309867) (lf 6641602578041397330052)) (node (lf 12617949348) (lf 15369789603) (lf 3441009) (lf 12617949348))) (node (node (lf 1679493) (lf 1630279) (lf 62129856946257) (lf 868369)) (node (lf 14698111123) (lf 7583965257) (lf 17249018097) (lf 138553766936676)) (node (lf 11745468587) (lf 1117012018828214424) (lf 3375433) (lf 11745468587)) (node (lf 1540250) (lf 1062975421309026468) (lf 3187075) (lf 1540250))) (node (node (lf 270353) (lf 1477224663142154248) (lf 1007735) (lf 98967321215016)) (node (lf 2214846489) (lf 14698586323) (lf 3482023) (lf 2214846489)) (node (lf 8707709976289488486564) (lf 139103053766869) (lf 3408215) (lf 8707709976289488486564)) (node (lf 12685058205) (lf 1117024664621449416) (lf 12080021509) (lf 12685058205)))) (node (node (node (lf 1597587) (lf 13624713411) (lf 68727060930661) (lf 16912523388)) (node (lf 46732801187861) (lf 7315497029) (lf 141303956185305) (lf 116561118134336)) (node (lf 55528357437477) (lf 990910679573217476) (lf 3473689) (lf 55528357437477)) (node (lf 8855301943827497320592) (lf 23623090208) (lf 3424615) (lf 8855301943827497320592))) (node (node (lf 79790579942186610048679940) (lf 125907571876035) (lf 1135039063399366828) (lf 12080021521)) (node (lf 117658348617874) (lf 16040730831) (lf 140754468831452) (lf 14227947604)) (node (lf 1433769) (lf 119311441764505) (lf 3473717) (lf 1433769)) (node (lf 35737953542185) (lf 1603340847750594596) (lf 3539313) (lf 35737953542185))) (node (node (lf 918828892453732484) (lf 5839118407) (lf 1657386792661942320) (lf 16643981329)) (node (lf 10537361557) (lf 941365585509941392) (lf 141304224751809) (lf 136355548954736)) (node (lf 1417261) (lf 122610379350171) (lf 3490121) (lf 1417261)) (node (lf 1548349) (lf 196820501020742) (lf 3416479) (lf 1548349))) (node (node (lf 1319057) (lf 128106595131529) (lf 1007667) (lf 117659019165736)) (node (lf 4362346521) (lf 14430134467) (lf 3178761) (lf 4362346521)) (node (lf 7449485359) (lf 139103053717661) (lf 3539287) (lf 7449485359)) (node (lf 139101174472885) (lf 1117024664621220008) (lf 13422362629) (lf 139101174472885)))) (node (node (node (lf 73733) (lf 14161600707) (lf 68727060930605) (lf 12885426183)) (node (lf 117110136283283) (lf 14027432133) (lf 16712007896) (lf 131954281152576)) (node (lf 99517145063587) (lf 990910679573102740) (lf 3244315) (lf 99517145063587)) (node (lf 31339638579221) (lf 827491) (lf 3359083) (lf 31339638579221))) (node (node (lf 756688309946753156) (lf 125907840344261) (lf 1957999) (lf 13422960712)) (node (lf 10330428900450345582600) (lf 16040714439) (lf 17248936159) (lf 125358687682646)) (node (lf 1333096279248805924) (lf 136903762026697) (lf 3440961) (lf 1333096279248805924)) (node (lf 66524279119913) (lf 128108474425541) (lf 3252619) (lf 66524279119913))) (node (node (lf 1433745) (lf 113263121064130) (lf 141303419363561) (lf 92369177608216)) (node (lf 14832345237) (lf 5839167571) (lf 3187075) (lf 14832345237)) (node (lf 7315365933) (lf 122610245066907) (lf 3211601) (lf 7315365933)) (node (lf 68723839311917) (lf 132506789388457) (lf 3539325) (lf 68723839311917))) (node (node (lf 1220755) (lf 8560262138234951729288) (lf 13651140118577370775602) (lf 136350717116456)) (node (lf 2885984291) (lf 1744981) (lf 3195149) (lf 2885984291)) (node (lf 16040452267) (lf 1826911) (lf 3408225) (lf 16040452267)) (node (lf 1581121) (lf 109412288176133265261412394) (lf 14362001413) (lf 1581121)))) (node (node (node (lf 1122437) (lf 1613893) (lf 139104396091621) (lf 15301640199)) (node (lf 6641530511650192507012) (lf 15906611405) (lf 8255266907) (lf 117661166649416)) (node (lf 99517413531813) (lf 1540295949585891398) (lf 3424553) (lf 99517413531813)) (node (lf 11363446580124630417428) (lf 876643) (lf 3342701) (lf 11363446580124630417428))) (node (node (lf 1417361) (lf 8412634141899923931268) (lf 16175194319) (lf 14362484822)) (node (lf 1270031589472165906) (lf 5436465225) (lf 1949918) (lf 138552827412566)) (node (lf 15637815465) (lf 1117012018962530504) (lf 3547567) (lf 15637815465)) (node (lf 66524816023577) (lf 128108474179749) (lf 3449251) (lf 66524816023577))) (node (node (lf 1695919) (lf 44535120453701) (lf 8892402629997261095088) (lf 10201415704)) (node (lf 1302683) (lf 6107619411) (lf 3326211) (lf 1302683)) (node (lf 15906250925) (lf 999920078253801626) (lf 3424597) (lf 15906250925)) (node (lf 12953559213) (lf 136905372803273) (lf 1089553) (lf 12953559213))) (node (node (lf 14161240211) (lf 120410416455883) (lf 8121147479) (lf 116560312827956)) (node (lf 1400995) (lf 186922681532436) (lf 3326221) (lf 1400995)) (node (lf 62126769446959) (lf 14967070935) (lf 3375461) (lf 62126769446959)) (node (lf 140750441906352) (lf 68727060930667) (lf 15301910628) (lf 140750441906352))))) (node (node (node (node (lf 1335429) (lf 5033730115) (lf 59930565189677) (lf 16643981317)) (node (lf 29139004497941) (lf 5167996997) (lf 206716307161144) (lf 136351522422836)) (node (lf 55528088969251) (lf 121510599237781) (lf 3277077) (lf 55528088969251)) (node (lf 132503030849709) (lf 1004422578034032798) (lf 3539301) (lf 132503030849709))) (node (node (lf 581639) (lf 97926090784102505085681668) (lf 139104127590605) (lf 10200743953)) (node (lf 1761433) (lf 6375989319) (lf 1711436586065690684) (lf 138551887888456)) (node (lf 8412490009117514285188) (lf 999917878962176198) (lf 3309873) (lf 8412490009117514285188)) (node (lf 12617949332) (lf 125359560868002) (lf 3457393) (lf 12617949332))) (node (node (lf 1417373) (lf 4899528771) (lf 62129856946225) (lf 1187946)) (node (lf 981871590655615122) (lf 101553901283135817486237712) (lf 17249018049) (lf 16107044970)) (node (lf 11611234467) (lf 1794139) (lf 3408201) (lf 11611234467)) (node (lf 12617859226) (lf 1062977070777794724) (lf 3219847) (lf 12617859226))) (node (node (lf 401425) (lf 1477224663142137864) (lf 974931) (lf 105564391079976)) (node (lf 4362346527) (lf 14295916739) (lf 3514795) (lf 4362346527)) (node (lf 1433647) (lf 121510733455517) (lf 3424599) (lf 1433647)) (node (lf 16980091061) (lf 1117024664621449384) (lf 12080685108) (lf 16980091061)))) (node (node (node (lf 1597603) (lf 14161584323) (lf 62129722662989) (lf 1187847)) (node (lf 83417800140907063963435012) (lf 13758980293) (lf 140754200363224) (lf 117660629778496)) (node (lf 55528894308389) (lf 990910679573217428) (lf 3490073) (lf 55528894308389)) (node (lf 3557187619) (lf 193520355377184) (lf 3457383) (lf 3557187619))) (node (node (lf 79791760533807327459983364) (lf 125907840311491) (lf 1080994217999302828) (lf 12080783412)) (node (lf 1253401) (lf 13893198023) (lf 140754468831420) (lf 131955623329876)) (node (lf 1433763) (lf 136903762043081) (lf 3506485) (lf 1433763)) (node (lf 35737953542169) (lf 1603336999258325028) (lf 3359091) (lf 35737953542169))) (node (node (lf 647215) (lf 113812943986883) (lf 1657386792527724592) (lf 16644186232)) (node (lf 12684861595) (lf 1080978823360118928) (lf 141303956250817) (lf 138554572243056)) (node (lf 3288703019) (lf 121510733439131) (lf 3162443) (lf 3288703019)) (node (lf 35738221977645) (lf 196820501119046) (lf 3441021) (lf 35738221977645))) (node (node (lf 1450129) (lf 8560262142083443769540) (lf 811091) (lf 125355600674856)) (node (lf 87045020344130017658339344) (lf 14430134419) (lf 3211529) (lf 87045020344130017658339344)) (node (lf 11879702699) (lf 995415378645057692) (lf 3359067) (lf 11879702699)) (node (lf 139100905971885) (lf 109412288176133265261609034) (lf 13422862408) (lf 139100905971885)))) (node (node (node (lf 172037) (lf 15235342531) (lf 68726792429645) (lf 13422362631)) (node (lf 117108525703317) (lf 15906513101) (lf 140754200363224) (lf 136352327729216)) (node (lf 99517413499043) (lf 1761367) (lf 3522845) (lf 99517413499043)) (node (lf 31339638464533) (lf 7181475939) (lf 3391851) (lf 31339638464533))) (node (node (lf 900803498022609028) (lf 125908377215173) (lf 7584211051) (lf 14227767313)) (node (lf 14563877013) (lf 16040845519) (lf 17181819102) (lf 14362165334)) (node (lf 1333096278779002888) (lf 119311307448473) (lf 3473729) (lf 1333096278779002888)) (node (lf 66524279119897) (lf 128108474425509) (lf 3375481) (lf 66524279119897))) (node (node (lf 1695889) (lf 117661570236615) (lf 141303419347177) (lf 98966247473176)) (node (lf 14832607389) (lf 6107603027) (lf 3195139) (lf 14832607389)) (node (lf 11611234469) (lf 122610245001371) (lf 3342673) (lf 11611234469)) (node (lf 68723839311901) (lf 136904835899593) (lf 3383707) (lf 68723839311901))) (node (node (lf 10403094675) (lf 8560262142083443753096) (lf 1859795) (lf 138549740404776)) (node (lf 1351843) (lf 186922681647172) (lf 3244301) (lf 1351843)) (node (lf 1958063) (lf 6376087639) (lf 3440993) (lf 1958063)) (node (lf 11806208975238779568160) (lf 109412288167125515646877738) (lf 14362386518) (lf 11806208975238779568160)))) (node (node (node (lf 1220741) (lf 46734412128323) (lf 132507057823949) (lf 868359)) (node (lf 7822122132367603810436) (lf 8707854109071898132676) (lf 2072701) (lf 125357748158536)) (node (lf 125905692598437) (lf 1540295950055694406) (lf 3457321) (lf 125905692598437)) (node (lf 11363464596172608667668) (lf 811075) (lf 3285391) (lf 11363464596172608667668))) (node (node (lf 1679505) (lf 8412670170696942895236) (lf 16175194287) (lf 14630920282)) (node (lf 1270064574955216914) (lf 7583965263) (lf 17249050873) (lf 15301689444)) (node (lf 1044931881915941000) (lf 977398781112287384) (lf 3178821) (lf 1044931881915941000)) (node (lf 66524279021593) (lf 1062977070778040516) (lf 3473785) (lf 66524279021593))) (node (node (lf 113261375897744) (lf 40136939708425) (lf 9445818464107209818288) (lf 131951596797976)) (node (lf 14966579355) (lf 5839151171) (lf 3350935) (lf 14966579355)) (node (lf 12684992677) (lf 990912328639266970) (lf 3473749) (lf 12684992677)) (node (lf 12953559197) (lf 136905372803241) (lf 1187973) (lf 12953559197))) (node (node (lf 1220629) (lf 120410282221763) (lf 974935) (lf 117659824472116)) (node (lf 1859747) (lf 121510599237843) (lf 3162383) (lf 1859747)) (node (lf 62126769446957) (lf 14967070927) (lf 3391845) (lf 62126769446957)) (node (lf 1153027620096835744) (lf 62129722712141) (lf 868357) (lf 1153027620096835744))))))
set_option maxRecDepth 524288 in
private def p1850364 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf401d85df09620c1c04f800b00ee052c0e445db8076177c25f87eb096114a60f6864707f2100c1fd86530c96130425741ed8c8e07b4201865303ce14a229dc4c1095914a629d864f039a01fc253862f036e14a40cf41ed8a76193c0e6807f094e191c1cb81ed0c5e06dc3cb819e83db07343238397075a15fc2c084e109c616e42e787d503da18cc0de86d48a7702bc01d85df0bb618f4195809f0016003403c83a90a75176e0e680af0752191c01d85df0bb61b941fc83fb0c961f343f5c307013e002c00680790a770e9c23c44e989d214ea372c0af094e191c1cb83ad0afa13ac2c486e50fd618d23f6c42f09591fae23f824907991b9601d85df066a01d404f45db894e191c1cb865308061f3c2e784e30b020eb2253c647072e040c37284e10a12162c3ef864f0bb61fb431987eb0c56043c31781a9034a01fc0e681e70fe2194c31e84990806129c31481b90fdd129e19c833b0c7218d416a822305f61d6c25347f1865e0ccc31a862901da00ac0dc80b48fdf03b405847ed8bb61f7c32786e509c2162c0818647072e1fac315810f0a0618ba3f5c06f00d604fc1ef86f30c95176e3ef864f0bb61fa63f286328daf1b5c2c047e580de01b426382008bb71f7c32786e509c2168c32385db0c960fec3f28635086e1f9e16284488fcb0cbc3f1c47f0c79176e3ef864f0dca1384284810308fe18f419783330c6a18a407687e307be176a3f1c7df0c9e11fc31e83330c5203b419786350dca138428481030fc2176e315810f005606e431785db01691f86037806b027d1f7e37284e10b721f7623d84828fb711f424147d985be134a3ebc1e70c5d1f5632386530f9f126420184a28dcb1b94315810f0c5e172c08186470f9e194c24c84030f96128a3e9c331065a18d43d386388f9f1b94315810f0c5e1e8e08187ce8c1f0e5c20282250755176e03f81a8811301c403783f907f61e8a030c60f0bb6018404180890ddd1f460f384b08f9f079c0d247cd899612b23e5c1cd03491f2625f84ac8f8f12b432947c5865e0cac31a82230c711f0e1cb879f87f60eaa26bc5c709ad13d627a80508dcb191c1cb879f0c960fec21b86e48f83078425747bf896e12b43dec365070d1ede3b782608dcb15fc08183ab0f6e1ef431a82230c720cac31e8249058a11242d085d708fe1b923dec06f00d60f8c09f479f8f3e191c2e584c10ca61eee24c840309411ee61be84bc8f3f191c1cb807100de1e7c1fc845f08c610d41ef87b78c9e11ec3dac3cb0f43162427585b709051e7e2bf81030c8e0e5c037806d07561ed431a82230c721edc32787b90f3e1e84317479f80de01b40d480990c5206f43cf47b98c8e0e5c08187b70c9e11ec36a85b709d616241e5843509711ede037806b07be04fa3dac06f00d60f8409f47b38982118a279c4f300711ec61cb83c88f5f01bc03681fa8f5b0cbc19d863d0c521eae16a87a981160be23d3c2230755135610e827289a7135426947a584920c623d1c4630c951e860d8879f840218ca3cec1d309491e6e11183ab0f331cd417b47978e5a0eb23cac20d051e09023c9c0f703511e46172835a86db12c4257836d0ea11e3e14b8295077d1e3614c82408f1700f401f80710866118a37ac1b3005602d21b5c36b0de91e260d887468f0f1c1c241478586ea12ea3c1c74d0905152e2d4854a8f030fe41df477f8e5e16e23bec3b508f1159e2de85668ef7175c2b147798e4215f23bbc47d073a1dd612483c88a5314a427087738b72122a3b8c01b002e0bf2281c1db0349137e02884df0a051dbe2c485d70a891db62ad85cd0ae91dae23982fa8ed313842ad82fc8ecf0dd41c74765818a072a3b1c1ed0961148627485208a3b16f428e47618e6e1c7a3afc01b00321c923aec237077d1d4621187508eb71b5c2ae4759872a0f323abc4e30aed1d562e685288ea717342bf4751884a0132287c57b0a1d1d3e39085728e9b138c2dd474b87c61252289c5c70a251d260f381c48e8f11f424347458036005c16a82fa8a3f139428f4743885201323a0c5b90e7f17342e5473d8656124a39dc4c7092114c627485308e73139c2b0473785f61cd62c185a90abd1cce2b087318af614ba2a3c5470e5f17342ad472d8df614b2394c3950e511cae39085b68e53006c00c83af0e0e1222393c5bb0b7a1692392c395075d1c8e11b82768a9b139c2a642a9849a0c6415483c88e0b1c14294420383da080a390c5d70b111c7e11183ae8e3b0e541d6470f85221c3a38dc16902851c66103828704f608a42a7c54f0b8a14fa210c3c307820a6c210804c8e2f0e5c1fd83f08e2b0e5c20183ee8b2b17242eb85948e27131425b415b8526056c02647118292072a387c29309591c360a281c68e170e9423c4709887a130425b47078afe1c162e685b88e0716a42c746dd8dba000a380c07f05f11bfe1c284bc8dfb03141ad46fb89ca160a37cc31b05f21bde2b184eb0ab11bb600181110dd91bd61b4804c8a0312fc25d44f58a02136601c84d909e91bce21b83ca89a7134c00146f1811a1bbe00186ed8072134c2e284f28dd7051c0e145538aa613fa374c4bf0971154e2e285528dcf056c0e146e58b120f22371c40d0dc3074c25146df88fe0f22127c24f0502086a36ec05109ae171c28046db8a02014236cc4a10daf138c2e746d588f61212369c0990621) (ReplayFast.packedGroup 6 0x1ef432983070c961f6c250881f87fa191a3edc7bd0e9f2084329430786ea1ef418384c50c9e13241b7805300ae0e1c1a681bf0ca618cc31e847d0eae18a401e803b09c616dc2dc84eb09c2158c2e5874f03e607123a7c099034e1bde0e6831b08d61292271c7db0c790c1e3de865306de18f40df83750dee18cc40f864f0e9e0f44321830710461724275858909c50c1e0df87bd0ca607340e9862f09260c1c0d3474f80e201bc247846106720cd421a881d0c5218d4076824908fe0e343a783c8903f194c038806f08fa12e421a881d0c8e126440f846307f21284412c5cb09c216e4241481f893211f43ed85b70b7213ac27085890b960f242508249103d15ce3bd857290471294410c4990c8d207e201863507a6190a40ec39d0c8d1ef61b781bf00ae014c3de45a18bae1682406c0990175202e39f857486df00fc01d837d06e20dbc405880d103711ec3274819837a205e3d68632902b110425c480b86de00ec01f837d06e20dd4406864f0f5a202a409c64b048a20463238437073a0f22407c58d0b76120a406c4bf0972202602b80550881201e1fd8646900b10dc323473d83ce070a1b7c03b007e0df41b881bf06ea1304403880506de18cc404873d0c9d201e403864f08f6201c327837506de202e31988098eae0d2a403c03b007e0df41b884c1037e0cac247845109712016260837d05c601c4037805500a600f401d846308f6193c1e884790ab6031c0e581010295200e2ad84788fef043c38e436f86fa00ec01f8371098201bc03687f6837f00fc01d81bf06fa0dba400c10f075d1ffe19984928ff70cbc24a458d858a0e22273c5bd0b190d2e0538628837f00fc01d8373069606fc1ba84e70f5b130c37bc06f00da08022adc00b001a0e9a273c4790c661fec32786390c7a0b5402b85df09ce0e8c1d282590022156c051833e8ab701c4035833b07ae18a413980ed043a0bdc29cc55b09c215d41c644e78c7218f432186f70c6a0cec3ff862907c60f74076862b0c9606e40c0838d0aea15e427084e70ab614e43f881f9039a1eb237bc47f05aa092411183190dee0bda3ffc07100d61ff410b821104e51ff6038806b00ae00fc2ef8259048209ca3fdc6390c7a11f424187f988fa0b542db84eb0ac60c6a3fbc1e103fd080e037806d04051d5e0de80ed090e0e342ddc7570b751be60c08138837f18e41ba803f00760dcc0df864f097e124a0dfc63d00da01ac37c807f037e18bc04580bb0c5106fe31e82d508fa0c6c2b184eb0ab216dc17b821d0c7a11f43f5800d014618a43fb86350446190c0d481210c5606fc24447f780e201ac02b87f384b209c23f5c06d00d6014c05d80ac8df30b5423e86f88fa71dec2db47ad80fe022c0d3862e8dcb014c01d807d018d14a601d85df00f202821a5c34b007e00ec1b742ff8c8e0e5c25382ff0a520eb42be84eb0b120ea4038806f00d600fc2ef847f098a118421a83c9048a092431a833504e6090410787f48a530fec294864a8b07060422542ff85fe160a2c7c2d504460bda2c1c7eb0c8d15fe24c84a089c70f74372863485ff12342538647072e138c1d683f907f612b4325847f07ba18d438f86390b1e0bfc3f982dd0c7d138e2be84eb09c611fc1ee86350fa60b4c16a82dd0c721fcc31f44e585aa0bda271c48d007a0ea401f842f095a192c2bf84e10aea138c31c833506ca18d431f82c506ee0e22271c58309ca157c24681ed0752015c02a803f007a00ec2ef82f505aa0bdc1b782230c6a0f8c3d684410c5e12dc0d4834b024e03ec23c4089894e191c1cb84e3066a18e404483dd0c960fec3fb40898c8e022425f87eb8ca6100c3f5408989c60cd431c84a70c8e0e5c04487f7875a160c272855f0fe11efe26284ba8f631f2432944e38c6a1efc16e863f08ce0b4c32384a709c618e43f987b10c951fce19c86290c6a07b425383a90c8e00fc01e85df098a1fcc2198365062608f43fac21108f11fce1cb807100de118c22f83df086a18ac01582490792162427585450afa098c1d6821d08060c4c1b286528f63191c25384e30c720e5c1d4803f007a110c3d847bf8c8e129c2718639072e0ea401f803d0b1e192c3d8c42f07f60b141d6857f09c2168c32383fb062e015c02987eb089212fc21a87be8b1f11fc253864700e201bc26282490fa613ac2be871d07f2100c22f8653086a14ec3d883650b1e18fc27283770ad20c623e9c249098a11fc32383970ac6162418c83c90ec30dd421a84b68a53100c04484cb0ca5138e1cb876083db129c323839700fe07b431484e30c7214a4199833b0c7a18d43b0c2d504461d82294c64f0c8e129c0f6862909c618e403f83970a5218f4198863504461c7c2bf858309c213942dc855f05f6119c24145298c9e191c25381ed0c52138c03f863908fa120c2dc84e10ab61fc2271c07f09c6194c1cb8339065a0c1c327863d08fa120c2dc84e10afe0eb41fc83fb0a76192a271c3970932100c271863906720cb4327863d08fa176a271c4a10b9e138c2ae85810fe21f4c31e41ed8a5207b43f547f185aa0be23f5c647072e129c3298499075a1b6636c85808fab131432546e5807e00f41d484330c8e0e5c038806f08be11fc21a87748bb71e1c1d641ed8a5207b405784a70c8e0e5c1d485db0c9e1b942618633037a122c3cbc70707591b9605781ed00aa)) (q (ReplayFast.packedGroup 6 0x43c1d8470f896212b4387835a917f0ac443142c185820e2245ec1b5090d1e3e3c782cc917706043e648b98d8e0b1435048b7873a1456124883e8a0b141428a48b585ce08c410d48b38672124a458c06900ca0e3a31fc63f00bd000e00d80030a8522be11282f6915b22b40dd81b10cc922b633381b50cf10b4616182bf09e90aae15582d087df10dc1f748ab83da190a454c39508060eaa453c3970755227e44f86c708061b02452c2c500560992451c021003e06a2450c0e10159227e1fe840d0d7d035618880d50619227617484788c1b03e430641a78352069c0af812691030cd4430c3d709291f3607681b903f118360ab81248bf3043438e431f88f60c7a2efc1010f99175e30280108b9b17dc00845c78be600422dec5eb002116d630680108b67182400845b18c0200422d7c5ef0021167e2f380108af71784008456f8bfa00422b5c5e3002114ce2fc801080c7177c02f40378bbe004201ac01d006900c600e8036804b018c012402d80c600b2017c06300610096012802e805b00940164031804a00c201cc5330071000e29980028a3714cc28d44dd8b3e137226dc5b509b514162da850489e316d427845238b8e148a23ac5bd08e914f62e685b089f3175c27c45178bae15ba065c53d0195144629e851089fb15ec2b544758b6611d227cc5af08e9032e28b80ca807313f401c44f789ee00e226ec4f90071000e26e800289b7136c00147fb88fe22023c5c39510c10aa623f82a88e570e54395477780de1e2a394c4370eed08a623d87288307019c0c140ef80ca03ba048c0170121044e00c81128037006c114471980361c62113c01b044d00be00a802e805b005401642c780d20b1a018c0150061023e00b808e8e2b126438a47c187ae1fea3c6c4cd0f81080e26682028e37008c3c642d180e20b4211fc023047d0b3603882cc859f01c4167409d803e027204fc01f013d028600f80a0829f053c38d40f180da03c211dc02304750636037818c81e701b407942418046090211ec0230479090e0118242824f0084093412580420492431c28f10c51e5601187948b97035c1b985a9809607ca2cdc5a90b3513fe27f84868a5716f429545978b9a165a27fc5cb0b71014627f8050913707642524571810e07640cd44fb807215c427d489988de0eaa44bc49908b70ff4251429788b60a5c23048958e7e15922a4c5bd0a92099226bc4d70005150601c822709ee16d42a0449787c60cec24b489381fa070a448c3a5104d223e24d84a0911b07342e5c5cd0b96128a445c157038522261f1832f092d154e163855300a1220644083c8910f0aec138488587b212422d0c4490b1316842c44883873a1ab2440c46f063921fe22584a310fb1cfc2d1487b846a0efa43cc1db03f510b602884ff09d910ae215804b085901f603e880290ef126438b487589321ab2439c049008e10ba387c35902c6033c387804c863f092424187d3063d21c62e78577094a03241c6486f88ca11b42438705033121b6262848e90d30b1421b83fd08911cae23d84850e560f323cdc1a9034a034c04f472d872a1e6a2d8c5b108e9114643484c508a21cb4435c43f097121a61c1870890cf007c011831090cb0f441e34451898a040429d886508a21242432c4c509711cb602f838509751716087872d0fed13fe2e284fe8e5b1cb40cc4863841a0a0a430c3c90ef20eaa42fc01f01a61d4239ac2f70e6a0eba41fc47f107d151e11182610a8e0bda42ec5cd0b96216e3dd864690b306042274857889606043f444e180e201ac122824909c12046124847f102120de19a883690ab1034111885389421d6c17b455d8b7a1572428c735075516062de8580909f159c18c450b8b7a142a400c395100121362de85489097130425d484985d611e2423c395081a1e9a422c5950c8d210e40283c8908310d425e483f86320f2441ec7030ad114de2d385369077100c32348398e82122a41bc3d70e4701c40358722906b12fc25b45a78b52169a419c249058a09823bfc4830efe0bda418c2e308f1132e20e807100de132c417c3d108c51cc617183268ac31584398819a905b0fec41547df8c8e0fec3ef882b872e0eb2414c8250b29208e0de81b70c66080c31741bf837e12ea3f5c1b7090d16ee076838d0b76122a3dec4c3097504060df810109751bde1c885798af615e22cac49907fa1282270c2710c690c1e172847882030c1c01f803b09c213041b8837305ca070c02a803d0296040423c44eb87f60eb2271c59507e113860df84ab901212f2183c03b007e12ac1b9837105ca194c0e681bf097a11e421a83070c9e191c24c84a50b9213ac2c4847b06df0e4c1e5430780ae01542628440837f014c1ba81bf06de0c1c32584e30c9e1fac31987bd101a208c0568575012a13840d385cb0ded1ef63f587bd00a600f401d81f3038a0d34063800b00aa00f4413c14b03852036036806b06722032411c06d00d60e241c682c501da18d4314833510191fae27187db8fca193a37bc1cd0f7a208c3294563839a1292271c4e30b7213842e585b709d6158c3ed86330f7a194c1b7863d08fa0dd4037806d0dee07ea271c36f09c51f6e1b7863d08fa1f6c2e584e10b721fac31781b109091fae3ed85cb09c216e41b7863d08fa0c1c32581bf06ea203c3ab87470c6a18a419b81bd0c52028c04c87ea8fb7) (ReplayFast.packedGroup 6 0x179e0d485e690cb179c0ed81a288df0acc141425d897a115425d41718262016405640b98046008412e860908de02e4302841d10c902e605c844308de097430488850086001c0b8488d81da022c058488588de001c12e860907b205c609881770dd102e6237825d0c12010400384cd110a124c098805902e2080405c80f08e4f0e4c1e581c3111a162a237c25d0c1211bc3028601898a232a237c009000a001c12e8609088611bc2b585b51282228c2cf8601086e126439385bd124f131c491c4b90fd705dc09847278302074c43f446f910a0f641a2c4c7008509760048007000a09742b583450046008423d87eb0bae12142df870308de0fe439383c488df0024003800504ba15ac1a2847b090a16fc2d3846f0bd61fac2eb8181129a112a3f5c6010012001c002825d0ad60d1400f8021091616e439f89230bce06ac0e687eb11d5248e0048007000a09742b58345091616e439f860108de17ac0048007000a23ac26087eb03a616d2475c4b90976038420747eb8012001c00284c10b6a15fe24c84a488df11ec0048007000a09742b58345090a16fc38187eb06de0024003800504ba15ac23d8345090a11bc30285b90e7e008c01083c507f21074300857f0b691fae2378605086a120626484b888df00240038005129a0024003800504ba15ac23d8345090a16fc38183cb073a16c21a2c1b5124509760048007000a11ec49985bd08de175c24185bf0b4e1c0c4a283db0bde09743f582e3129e11e212ec0070012001449985bd08de175c23d84830b7e169c4a283db090217cc12e833d014e12040048005000e11ec49985bd08de175c24185bf0b4e25141ed85f3068a09760038005001211ec49985bd08de175c24185b70ef616fc2d3825d0bc2029c2fb88eb05aa249c18e47eb8bee1ca42d8425d800e002400289330b7a228c2cf847b0fd616fc2d3846f0bae23ac2f787030b721cbc0db808b004600844a783c507f2253412e494f8e061c9e1c9894a88df0f540c5425d88f60f2c39383cf08de097417d494d886e16c24a2c023003a00841e3813f07f205e43008437089523ae011801d00420f6c1e3813f04ee0fe44754933800e001400488a30b3e11ec0d88009000a001c00f8021090e16fc3818945039a06ac2cf81d30b6a18041ce89330de6175a499c41d1265251624385bf0e0600240028007004600844a283f9078a24cc1c985d712971bcc3004945890e16fc3818009000a001c4a285d712931c143004947873a0f2a4a2c009000e0014499841d0c0216d424c84fe9283002400380051281250e0e68009000e001448fc7cf0b610e1625c84bb123e103c1c2860092830ff42d848fb893223ea49fc181127b0b1422648b78be60b5425c84bb086a0dd445b410b839e042c0cc44f189e200b2462c1d1118914be0e9808b033614bc29587390b9e0be4235879c91b70de446d493b865624aa296c40d09510dc6045852c862b0104011801f008a0c4418a82e506e12006087880092730f7c0c549378a7e13b4012808b044d24d60b9814a9267008c01083d5078d24c6011801f125f0d94496c2e5062524ae17188669253081c13d4927849217ba492c1e10385248e45185e69237029c48d49218512139248fc009000e001448ec3970b6123ae0bc82bb089d0e160048007000a0e141c085f70a661274475418b803a00840c54797821e1e5c242418b831604fa48dc8c90bed103e21f843d00c50e6608785dd0bb2004c20783990e3d14b6087852d0339010e021801d004204fc0b8818c92030dd43de480184461c7c0ce846f12010e6e0048007000a0f7c400856a87330e641cd86ee9233092436fc39d0dbd245e05d80db01e515ce16a87a50ae6163229cc0ed0a721eaa48ac4c70975202e405858c922716342bb85750ace1cfc18c846b094122de45b860085630ac41af47a588fe1e9236fc4370dbd20ae088882a907b11fc18e883d079924463b782648dbb092c12686dc83e307bc0f8804c82b307140ac81ca8e4f11243938484921f04841e0490983a606b40878908921b160c485c7530b4524262c0852b075a11c40cc4907850e089a376c1090dd9226e23f83cc8ae3226c2368570810302040c8819a920b00cc13a4705873a1bca18ac01f00460c521a4c2d7069115b604587eb0e0a066a288c5110ad9240e134820b047920b6087882c92031ccc17d48ff843a01fc17d406980d2019c2264743884e1d0a47ec027063923ee1ce853c8aaf00e42ab440f844a103c1d848f984920f2423783189017202c25043a187420f2a47bc20d051e08f247ac8e3062513c627884f68a8b151413048f385860a3422448f181d60e32477c2e306520c32430c33b10c123b61e083c507ae08ea16fc2df06310b4603482d08a8b1dec2a248eb85ba14f2474c2d50631239e19a88d881bf037c1ac48e585e611e206fc0df06bd238e06680770139106620c85f891c318bc02f48df8ba615e41c648dd85c20c6a46dc2bd071d236611b830c85b70b6c04282f8885312c4257842906d5235e3d482d905b6135a296c52f0e7214b437d88d291ab023427b84f1004a04da2b0c5610fe1234e11182f708de1c7a0b6c16d0269087e16c821f05ed234631488cf814e18f2466c22305f9232e1e8849091930b5418d48c785aa11d2462c08d0335230e01582669183103c16184488763))) (q (q (ReplayFast.packedGroup 6 0x1c002839b00c60ec42eb808d010a10441cc4137817217f41118007000a002449c85d7072a0b1409b80b90bfa088c00380050012228c2cf85850e72153413082490b9a029c2bd81bd81160bf209bc847075616d41fc878c80c7043c40084710e3d010e02180630c1102c605c85fd000e001400488a30b3e11cc16a83710b9a029c2f040638e76004a021c013032a02e42fe8009000e001424585bf0e06010c2f1847b0316175c1ca840e8087004c00f802110ca065424585bf0a3e16e43a98043017217f408785ef017217f4395825f026d010e05c85fd021e00240038005123a0eba009c01f0042004c2f7821f0bcd004e2f58009000e001405885b30026018c021856b032a122c2df85a70012001c00285d7030202e42fe8023003a073c13982bb037a113a0e7c0b90bfa09143954063803e002400380050042073c0d1859f00c617340048007000a02c42d982dd0be617ac0ca87dd0b82143c0e8421f8012001c00280b10b660b742f98195017217f4111848b0b721da404589450bc1018e0038005001202c42d982dd0be6065416a87470b6e1dec03185ef0492087a031c2dd0be600240038005016216cc0ca87470b6e1dec16a847d0026018c122831c80c7002400380050b6611f418b85f300460074139827505920d04052891b00c60dd421f84bc843f11f418e41cf839e130447541d18012001c00280a7111a15ea0e7c005000e00242da80b10b6602e42fe87dd0b721cfc4a14013803e008400985e682771194235877e802706540048007000a02c42d9848b0b7e152c28f85b90eaa1cbc3a980b90bfa0b742f985eb0bb2004c26686050276178c1f085ef04460e541d5871f02a604243b48085011602340e7828b043e099c26984ed0059073e2ee85d90026136427984ef09a600b41238262827702e42fe85dd0bb2004c08785bd0fee1c94112822110ce06440c784d309b604ec0cf81cf03a213da09dc0b90bfa0884112810f0bba004c045893711aa054409d4867817217f408785dd00260674085808b11a916f605c85fd021e234a266c1950012001c00280b10b66122c2df870308f62522207c94d079502c600380050012228c2cf80b90bfa0b742f985eb0162178405384cd067617dc2f78223014a16f42da81d309ca15742e7852d0c0a131420784b88b7b12fc45b40b1800e001400488a30b3e0b742f985eb032a02bc04580ed0162142439783150b6a12fc2de849309760c8c19f45bd89260cbc299c8a109750c5629784730f510b760048005000e16f406d857b127617dc451859f0bd603b418a85b5097e24c42498533066a0b741bb85ef10ce15dc1c648678ace1e9218ac0b90bfa00240038005093e074c18a83350bde247c07685d30af20e341c882c50f0a131430245bd8012001400385b3000a002400388a3110e16f42e682e30af617ac07687dd0b8215e444d85b510ce0ca419185ef07220b1442586049137001c00280090b3e17ac0e980b90bfa002400380050b721cfc48f45bd817217f400380050012167c2de85ea910f02e42fe8007000a0024451859f0bd6133419685f70b7b1e2423e85b90b6e1cfc3bd85690a6624c42da81d3123d15a616e837706351336020801f003a245a0cac009000e00140ca85c7099a16cc451859f036e178405c85fd08f60e543ee85bf0e060f342b48337065a17bc12485f68ad302e42fe8009000e00140ca85c7099a16cc3ee85bf0e06228c2cf847b072a00740db85e1079a09142e085790046007c05d80a701c617dc1248391110e16ba29ec785071913360048007000a228c2cf80db0af606cc0d785e30b7a0e0e49c85d7098e02e42fe893b0bee11fc1ca8007000a00241c183350bde092426685b5126214cc16e8377063215a4381889a899b092423f80b90bfa10343c289128707124c266831481b7010400f801d11660ce405d80db062a13340794195832a173c2b3874d0fba182429e8009000e001447d83830bc514f60038005001206542e7874d0fba1824451859f0ace15ec0d789010b79065629e8565000e001400481950c12228c2cf88cb0bd606b40d785e30bc20e0e1c1894507c616ba4a2c0b90bfa0e5405385f705aa092441e48cb8a7a15940ca8609098e240405388cb0bed24062638007000a0024451859f008215ec0d985e3070604f410080db01e114f600380050012065430488a30b3e14f42de84c7128a15ec0d985e31202038425d4945800e0024002853d0b7a131c0528901128312e4499c0070fd524060038009000a14f42de84c7025a12ec25c82b700c514f600380050012228c2cf81ad0bc614f41a2849087070e0c2fb88cb068b13141a24383825a001c00280091146167c05380ab0af6018c0d78383122a16f247dc007000a0024451859f035a06cc2de85e1014e17dc26388cb8f0a221623f88c88a7b02e42fe8009000a001c1ca875307be0f8c2eb85ef04460eac0dec3fb0b6106563ee85b9003e008444281bd0bc216dc3bd88cb032a11b4235847b0012001c002853d0b6a23ec2d8453d88f6240448d4195800e00140048021003e068c2cf847b0e5e14f4239819505f1232e0048007000a0e140f085b48a7b02e42fe80a7072a17dc16a853c870b073405c85fd094a12a4232846d081a18142648384837b007c0048007000a00840de81b710ca16f2442c5eb0362) (ReplayFast.packedGroup 6 0x224327847b090616fc38186f30c8d132e3ee864e89471f7442e85b8893b088c31a4471881a192a0ecc73f03b2118e43784a488c311ec2ed445390721282227c0890c9e015401e8647093211ec24185b90e7e12842528403039a2244321442988520c32223c557058d10ce2d2841b90d2191a207c0890c9e0ee63a687dc86d711ec40742d785ae1dfa16ec40d0db20eaa0dec7870755022623b805300ae00fc080836b0112190c1d183a5050600dc16e8635065e06f41c18386837b0224321864705ba18d41eb807100d60e8c02b836b065e096413983b9037a192c404821d0c7a040423b88e70c720b5401f828300aa014c1ac863f093a0e1441a8652870b0ff4429434586ea0ddc1c242dd8c8e0d14325880905ba0dd441a83410ca50b761a2864b0c8e202416e86e90ca50ec63008642868b022432183d100e201bc1a284c508c10d16044864307a206f42298490837b01c403784c508c502261b58101007e0ea404488ab07610226044864b07520dac038806b007e18e41cd81bd0c6a0cbc1ee840e837b0224325836b0726191c17f863d037a177c329840305bd06f6044864b075200f401f84510865022622183a906d6040423b803f011206f4329840d068a0b3c20d8639085322ac189441b888602240de8653081a0d1431a839305bd0d161d4836b00e201ac01f833507360d14207c7fd042e09ca1a2c36b067618a402a8057091a0f8c3158345081e0dd422084b6881f15d41c6839981da1fa20dec4430752040401e803f083502261b5832f0c6a0b141958639066618a4044862f02020e4c0de85850af20e6420782df0646194c21a87630c6612dc0768766873304041fc840d0f6106f61b5832b0c720cbc31a87c502020e4c1d5884707f21ec2044c36b0726022432384a709d502261d4836b020200fc1cc83b10c7206f431a832f067618f4314808b011110860e6819e837b00fc080836b07520e641d886390b0a1ce411181bd0c520ccc272863c883710bc3e441bd807e04041b583a907320ec431c82230b0a1ce40de43b188ee0cd4167831287330ea4455836b86d6190c1d8864b007e11dc08083990c720c34108823d043a124c32383fb086e131c25f86330ca622a43a985a30b061d2c31543b1898a124a1ccc4930faa0dac321849307260e641d8863504460eac37d85d10c8e12fc2ca8652881f0e4c16f836c87630e6401f82f506d60e6c321849300e201ac13b83e30c5612fc32983450b46201442b434587261d4c39f83ad0fee12a4081834487370844120439986d6201c321438586b218fa1b5c49306d61f521c1c0c506bd0dae249849506d60db625f865286d70f5c31a83410c8d0d163e5862e868321a42d1873f0b290c8e16282230892242c1d542df84461cb41d5846b0db10b7643485ab0af21632167c211047907fe037806d03fd0b26228863d09960bfc32142c1924a18ca0bdc7db0c6504e60bd8138857b026418742b180de01b443c428d83520694069828c854f06940f2c1e303ca013214ec3a5035206941e083c301a60a6c146c16300990a2e1fd87a684eb0b8c195830c82a70a7406b804c81930b041c4838d057a032427a413b8eaa1cfc39781b10f3a074c02182db08da1264437813b118a054c020828d0072167420d426785ca0ac43c84263811a23c43b687f084bf18a402f424781a6027210fc4370d0508161ec83df007a00fc217420188fe18f43ff832b08f206a403c813683e3139c2d287e683db05fc27a41d1862607b418641cf840a0b7a0cec05500a6015c16982e506320ddc31f4195843a01540298057032a01fc18982e50c7e0ddc2dd41958916170428787ee816b0874171831300fe02d4477825f0c69062e1fc844702db12cc0e681f8800b00140f8415b800a1d0a0a8c0050e1d04f60028428826f00143cd4135800a0db2086c0050ea103c6002836a81b700140ad40b9800a1082026c0050099008604580ed004202d446b84ef005d02c619b809c808b103438e404383a612a2020c22504421bb2011c3950082008c021804480c70c74153831a80471c742fc8022808b1b6c09a815109b1010e0b683ca80830434011c1070ddd00460028010804304240c7819c8013022c004401f898212e200ec4a308d20eb2009c0dd01590026111873700c5001e1ba84bc800b004c0048007000a007c01080410b66010c4a08195017217f4011801d000e011426481310e56017412282cf04e5010e0098021008202e402184c907cd010e00380211245010600389268043007c00280210c120f8c1a28497111214ca010c0b90bfa002400280070026007c01085d7072a11ec3ee85bf0e06252a010c3e10315007e0ca80b90bfa002400380050bde02c42d9848b0b721cbc06d85f30446007c27285f6803f17bc06d85f3032a010c0048007000a02c42d9848b0b72004c0538009000a001c2bd8041015603c400f85b5098612e4100813d1265007e39f872f017217f400f8009000e00140108385119a068c045859e81b7010c0588013026e24ac19180b901b504de00980b10bee010c0048007000a16cc2f780b901b60dd418f40db897613241f240b1808617bc00981950012001c00280b10b8e24ec06d8137000e00140b841378012001c0028382816302e42fe8007000a0024451859f044604dc2b580b10f3202e42fe82230012)) (q (ReplayFast.packedGroup 6 0x18f210ac10703ce041c0c584c10752040401e803f085e12ca102c0f9024d00b6216802c840311f44674107820e194a0ffc1d30f9e191a0c5c64f0316194c41d87dd0b7216fc39f87030942119425c84350b7507de39f8042803b074c08789090b9e007437086fb08ca16fc24241b98e5e1d4c2f141958752040401e819483170ea4080864f007a062c0cac03f0fd9062e23d8647072e0404030862900e201ac3ee85b90b6e1d4c3bd818b0c6a06e431c84ad07f20eac1d6821d094e09c4053821283171f742db877b0b721d4c23d8647072e0ea408084ad07f20eac3d3821d0c7210a40ce82e3049218f205ac2e30581018605a86531076018437d85d109421d3c05ac101016a12c40f380b500c21bec2df87dd0c9e161c08084ad0962062c0e6853100aa014c02b88e103ee043c0ca862a83ef02240cf808b08f2167431c4195840a02d603086fb0b7e02d425f84ca816b018437d85d10b7e194c3ee864f098a21143254061872a018405a865310760eb20c1c1db03fd05ae0fb81f902d6060a05ac4a7020201843298647080602d41ca83a900e201ac02b82010c6a17840ca83aa84030184329864708060ea405a83950756087421482e30c7a11fc124819d0aca07c639f87ba80c302d4030864b072a0ea402a805300ae040426084ad07f206e431a83ab043a10a416982e305ca18f431f838706ee12dc21a851483730ea408085e1098212b41fc839500e201ac02b871d0756129c0cac21d081e09c205ac1010c720184325819509820e5405a864f104611ec24485bf0e0601c403581b90c6a136c38e83ab094e08741388245079906e631c80610c9606541ca84db0f4d02d62ef82c907f202d443641958c72018432583950ca6041c262883b00f202d61ee849d075501e61d4877680c3022423c80b50ca61034022839507560184221819509a207c431e8633043a040c02a805300ae01e447087f70c561f8423f821d072a12341f184e10c6a0f341118591040218e203cc47f015e01bc03581b90c5604fc0d4848d00f213841e681370b22080627e819c837303b40578181037211fc0d281a9039a01e40fc81370a6a0c0c2b384e1033907c6080821d02060e54057808900e201ac3e282750c720b7c31a827707c618ac087862f08f20bbc09b419580c202d432984c7020f128c3274061816a194c030864f08f6120c2dc873f032a18cc2068106832b0184327847b0f0a1d5a083c4a9039a07fa030c395016a194c20683ab015e022402a805300ae018447087f70c56124424983e30f8a18d419f863d049211fc1e6859109fa1762030c395016a194c20683ab008a040c3f2863301da06543158419020e110c1d4849109260fa43e283350c7a18e40d282250442073403087f10eb614b20cac39501121244249820107c61f1431a863d058a09241e6859103e215e42ee40b5820202d432784bf095a06541fc805500a6015c47087f70c5608161028490832b040425f87d0831712fc24887e50c6606e4102862a816b20643ee85c309d2040414580b507f212b4261863301da062a05ac2150fba170428785bf0e0611ec080839507560f343d6863301da065405a863c85171f742df870308f616ea12cc1e70965085631c839500e201ac10a8259100e0eac10e85e684b30e5431a828b0c8d08563ee85bf0e0611ec1ca82451085084e31e82d5048a015402980570c7a096418c821504260d122f3c7df04e10bb617782ed006d178e44c82f68bc30b9c11584288bbb1d841c745db8b6e1dec2ecc479033b0b8c0ce863c8b7b06cc46845bb872a0f2a2cfc1af0629167617282e905ce1b9401b858f81fa072a2c6c403072e1f3c2bdc3ad039a040c0d2456d88f215ae17982f1006d155e037806b01ee04fa299c21304a913de12487fa89db0b543bf41d783ae1292050c06d00d600ec05d8075014107b60be81ec89d710540bf844a889f0bcc37e439b843a0efa192c4a1043a1e02160c08908f10746107847881130744044864f0582190c23d84830b721d4c27541d189da0b0432180890c9e11ec0e88639089e194c0808393090616e43a983250c6a1e9c11183f90966029c0e680890c9e11ec0e88639090616e4397844f0ca618a41cd87d689eb06a403a8136873706dc2b6808b0ed50c960e882c109ea13b401f839b00e201ac192827089eb0224327847b090616fc38184f489db0b0432180890c9e11ec0e886390c7a120c2dc872f09da163c31a44ed80ae13b416086430112193c23d81d1090616e43a9803f073601c4035827109d713ac3ef864a89d70b0432180890c9e11ec24185b90ea6113c3298101098212b41fc84ea89eb0224327847b072621041e544ed842e0962275c4a70e39136e1fc853a83a3074410882c1099b03fc1d344ab89061c1c1d741d185820404321847703a1103e4778258876701c4035823704e50b5e23d87a10e510b061d28055007a052c22786530582103c22786530766133432584db0c7a15dc044864f08f601c4035805500a6015c255837506fa16343ab863f0c6a18a4198872304ee18e410e82d68957113c32983b3099a12aa26dc3a300ae0c5c12c844f0ca60ecc266864b0112193c23d864700e201ac24185b90b7e1cbc38189190c6a09cc10e823709ca18e2266c07100de10743d943b3876613343258101089e14ec32944cd8726) (ReplayFast.packedGroup 6 0x193c31c80610c8600ac31a808905820f6c1e9848b0c56192c2dc85bf03021cbc2d382e305d209940d488ff07890b8e1fc8805089509960308643005618d41ed805504c90b060e8864f0c72083e0308643005618d4044807100d60ba423d84870b7216fc397870305ee08741df8273011e204a0e8c0610c8600ac31a883707ae18e424887c110c218f431480ed041e07442bb855d06da09de0308643011201cc1fc839b09c9083e005811b026d07460c5838c80570744047802b0c9e131417f402b84ee18f401f825b0056083c160427788fa120c2df8703049220741e6420f841e0b8c11d41d183a2191a0ffc1010965074632581ff0602194c13b864f058a00ac10e8089060618f441881d084ef04043e441ff8c9607fc13b43038e5209243db41ff807a00fc21884bf00c2190c01583bb0112123c0ff81d18056096c044803f03a208ea180c3fd00e50bfe030864300e201bc41742ef8362074c437879c80570224030864300560efc047864b05de09de32782c50c8e0fe423d843704ee1122177c08900c2190c01583bf011e00f401f843105de18f402a80570882022425f8835091e0c8423c42ef805601843218089077e0fe4047864b0c8e09d616284370b4224620c5c05500a6015c13a402b8316193c015863d00c2190c12483d10c960ba423f881105db164427e831c85d3022410a42df80c2190c08d809906260ba4173803684eb0ddc13a863e84ef1e0c2d241f78ca606fe40f8072831700ac31e818b0c960b5c323418b811e018432183d5005618f423e808900aa014c02b818b03ee238424485b90e7e0f14081860d04ee194c26081bf0a7509de0e181cd08c507de015863d00c2190c1ea808f031611f4044805500a6015c1e2811b04ea18fc1bb81f70b6e121a13ac0890ad907de3bd8089042a1e920c5c62b036a06ec3178079856218ca015c02b0c96062c31780610c86022404780790789062e015864b011e018432183d5032601843218089007a060e1e280bd81ee0492047c0610c860fe420e80bc805704040308643011e193c1ec82750c72062c18b862b00ae015402988e10b7a23440c1802b0a1a147c37c87e88317040413a80610c860154053826509e9060e315805700aa014c47088d101160e6437a408f8772023a05ec0730ca5023e04783f900c2190c04483c505820bac17686e501f2072a047c5a5058a20142244073811e18f405e864f00e6192c0c585cf108901ce03981f70992060a05ec7e500e5023e0fb80730a06018432181f700f3022408d82ee80e709dc2e985790b92145c2e7855d0c6607dc0c980790c720184321808900aa014c02b82df02360bfc31e82d505f211e42b5863f09360ddc478838d069203b40738073011e141405e42ff81120bbe176847885bf022423c81a905a61c0431c427783ee01540298057111e12a431f81cd00c2190c04481a5023615b2132c11b026107de03c863900aa014c02b88e103ee099413b82df0c66010c0d785cf0c5223442b380a106760b5431a824906390b7e3f2827784ca015c02a805311c2193c41281b10c6612a40e687ae84cb206c02b805500a6238403c82df0c5206bc3f441f780ae015402988e100f218e40fb864f04ee099423387a90c520b7e05083330fc509960fb864f04ca09de02b805500a623842ae827684cb07dc327805700aa014c470826504ef173c02187e884cb07dc32780890ace099413b8479093e00f401d856b0fca0b260f9889284ef18f402a805300ae15a431f426580ae015402988e100f218e4044834b0f520856169847883ef2084229407983ee193c03c82c100c2190c1ec82e705d2155c01b41ff860211e203cc0790c9e07de41082c105c6128431e85cf031711f43c140798c56062c195863d00c2190c41b863500f218a4015824903ee192c1628549086507de03083b083170184321862b0316018432188370c6a01e4314802b02020b14219884d1186099410e84e104ea18f203cc0610c860ce403c818b8c960f44436407980ae0154029880d11c2018432188370c6a0b1403c8633020f131c459407990b201b60fb85a280c30154029805700c218a4036810700f212fc26386530c66085440688e103fe173c0c581ff0ba2169c0368079097e194c262864b04ee12541f1841b0c6907fe02b805500a60184314806d042a20344708079098e18cc25f81ff0ca508560368079097e194c262864b04ee041c31c8495042a18ac1f1863505170e5416f421580da01e425f8653042a1bec2e8885a842b01b410a8079097e194c262864b020e0a2c2d1873f094214b4234857a851701b403c84c70c6613143258107100a160a10ac06d00f212fc32984c50c9609dc145418b921218aa03cc06d042a0e540c5807907ba18d4329810705920b7c31c42c980da01844598628842b01b403086291166062c329864b04ee0854145c061014218a213bc10700da0184314833906660cec31c863d0c6a0b54111885505ee11a44284215820e01b40308629101a124c31c8333067618f431a819585aa1cb20c5c06d032a114431e82ff0925041e08083f9020e20ec3e3410780da12fc26284710ca501b603086290c9e0804327818b020e120c2dc87530982192c030862900da01ac10a87df01750856327805700aa014c10a84830b6e1dec04484790a520b94171863f0ad2)))) (q (q (q (ReplayFast.packedGroup 6 0x1bec39c85bf09061ac427286ba88771d4c39f84a1073506ae0f281aa886709ac187442d889e106c1ac438385e60e0a214c6c908521b42106c28f041a08ea129c253064110a635283410d99109616982f105e6108e2e3877f0b650ba6233847b05d21b42210c6850cf60d04341441b841a0042129c0a904a60042207c07b01590f6e38388a887730dfc1d8835887671ac436886bb05aa0ba21d8c2f1075f0bcc008439b8d8a1b2c3cf86ce873315742cf420b84d2082c11f43878d22074c34043858d4e1b2c35e82d70d9d0dde44f86c50d960fec36743718d8a1b3c3e186ca86070b14181436d92320d2e2c48868869319fc34189190cf50d1623d847f0d750cc635782d50d710c861758326862b0dfc1ae4301875e22a4341810f0ce10bfe456848a852b0dfc21e829485fb092435b42f784921a8a177c395073a1afa174c6cd0d92010435842e78d6a1ae43e186b685731aa435c80410d6d0a561ac82e5048208fc14a826905710b8e06e81ca85bf10ec1e5410184461d4c397860f0e3e0b6c17e810105ed07be0f78425095d099e172826710c60d7a16cc0eb01da13c2160c82d07f6243215bc8390f39060e26484ba803f10fc00f40d58652060a04ec31101aa0272158c313016e0c32157c08909790a2e435828b09710a9e1958730853b0f8c19a8494853704ac008428d896212b42118004851710f401b427783be077402642658966087e0f581e90099085621b86b884270e5c3e7840309c5054e25c84bb02ea0adc01b402b8056054a107c02b054d081e015829c800b00ac002415b8056056a0a8c02b02a104f6015813c840700ac42f4135805604d2086c02b021903c601580f081b700ac06d40b9805602e201ac02b006900c60158030809b00ac026420180560d9c1b1804c83ff06c436a41f787460e942d9405f80560dfc1c0805e80ab135c26c818f00a907d60158121121e0f0c14d828c83cb00ac0f241d182c6068e0b081a2837f0e244788446836f039c1bd88de836b21f4224419f89a212ea0cec1c302ea12f20c5c5450639060e128832682d310f425b414f8f7617442cd88770b4e173c2c08403072e0eb4224844b01ea0afc0b486db0a46053a0afc15f038505ee11182490f1505b60238372824b0e541d5410b843e1a12084c40d0515040616c81090de102d61488282814305240e1408f8f2a0d841ac80d105320dca045c08b035e1fba044c177006d01e60d9837080e7101c415407180560334026404189320e1200cc019008101be23f88f880d7009c36e4061836a1e5a02bc1af0a5d01560d6810a80a711f4464403f840e241a01ec3a3116900ee1578532806f00ac02f401380f6004a015c03b00c2190c0158635007e0f5c32783d30c960f6c315818100ae0154029803711c207d445686d50b7e169c17185c309d200f431487cd039a074c0ff8652807b00ec0308643005618d401f83d70c9e0f4c32583db0c56060401b81f5115a1b542df85a705c6022401e806b0c7208dc03c83c5001e0492035c0610c8600ac31a803f07ae193c01d83d30c960f6c3158181006e07d445686d50b7e169c1718089007a01ac135818280d7029c31e82d500c2190c0158635007e0f5c327803b006e07d41ed88ad0daa16dc3bd85b90e5e11ec18e84e1043a0bda01fc03b00ae0154029803711c200fc0d881af0c9e01ac314403f80de193c01f8653097e01bc248864e80df00ec02b805500a600dc470802b0c6a01843218089041e18e41d980b5048a18f423e85db0f1100fe03983f9031618e404480610c860f04081803f0c52015c02a8053006e238401d806b0c9e06c441c82ee80d700ac31a806110c2190a01fc03b00ae0154029803711c2074c0d7808b033e1ccc18a403b82f618cc02b805500a600dc470802b0c6a01843218089007a00fc0b6862b07b600ec31c82370e460ecc05a833703160f0c122863d0c52023c081847d036e10c424181010b7216dc3aa877b033a0c4c261807f084212c201dc63302da18ac01d87ad0ca500ee3ee85b90e7e00ec02b805500a600dc47080610c8600ac31a83db00de01ac3d7813f039a040c231403b80ae0154029803711c21f742dc873f0b6e1dec397803f00760bd424f837300c2190c015863507b601c403581b70f5e18a40e680a104021294198846b0426135417b416d82da205c329807307f2062c31c80610c8602241df821d037e16e4397821505ed06fe02b805500a600dc470847b1179062e015863500c2190c044875c82db18cc0308643005618d41e9864b03ee0184321802b0c6a0f4c02a80570986205203cc02b0c6a0184321807100d6015c11b80b5066e1fca01bc03700f2193c0b6862b056206ec319416d805618d4030864300de01ac09083db027d01e60308643005618d404483d70f8218f40e886330406194c039816d07f215641e0877b0236062c0308643005618d441b86390f82221431e4037806e01e20b6c07307f200ac31a80610c8602241df8277046e18e201bc0610c8600ac31a808903a2099411b80370ca601cc1fc81bf077d00de0308643005618d411b864f0112040401b83bf078a0f6c1e982df091618ac32586290b86060407684e902d900de0308643005618d411b8089011e192c23c889d05ce00dc08d83c307b6122c31585bf0302169c17141bf87a606fc325426583a2) (ReplayFast.packedGroup 6 0x46c167c3b108f1057e1ea860d02bd0a6624284ac850307a4078426d84020c4a135c2f106b60d64060827f009909a6062844f02b207141b0820101ae0a441b9424f85ca080418980b10619090e127801084830c341898099068508ee054808e841b0a04008416d850200da068c0c5011d02ee025816c811f0e8c1d2801080ff0ba404785010176034403f829905d2090c1358903043a0c841a2825d05cd023e03f82990176034412082f105d2023a094c69703a61a1a068c3bd076a02ec174807f053204a41eb88ed0976083417884bf01a104a603f812901e21df41a78158830b0b1434d4129861e02ec10e812904d609a41908184825302ec174807f0532083411d82f101a103ce4a383cf04921a8205dc2fd05d201fc14c812912060a9c25d84c704020c2c1b3830505ca0b3c1368159018603cc05d840e85fb01fc1b2820105d20a6417e830f07ca08ac0ac80c50022051c0e18277033d0bf603f836504020c1410e8237046209541a2830f037a056424380c5090616e42df873f0a960cf40a381c3039a15fc17e433d8bae20a42d8430f85d20972184c66b0d5a1aac34682c10cf90bee33986af0d82143434242cf859e11e2174c07f05f603c41a6837f070200dc15cc1e90e1906161d982e909e20ae424185b90e5e1cfc2ca818485f701fc14c82fb06e6035c1a681c485f70b2403f42d789e21b42164c34d02b2080203cc6890d4e1acc33b86c500f2198a0b2c27702ca0132147c28f0d4101fe03f82f10fe90ae635784ed0d7105960a28164852b1a8414787d309050a3e35686b704cb0b543d2423f898a21aa07cc0110143028401b407f81f201fc097805e847b10fc264845e80ff01fc25340f980fe10b445f8383002101fe07c82e504ca08fc1ee82410096012403f821d0f920b9417982eb047a123a132c0f90f9211dc07c82e5077a23b4025804900fe0ebc1e8823d8316131c16441bd8a061dbc231418b897612e41bf8177088103e60c5853b05e603e4008812b07cd062e0de818a8417122433b41bd85e6097400883550e22017a0c5c0f9043a0bbc175834505ca0ecc1bb81bd062903e607c826b05ca0bac19e412785721af208ac1d308b503e617582e5022a03e4169821d024e0b942124127868a10a424185b90b7e1cbc2a581850a060ae427686af05ae1a6a08ac2f3002203e429d82e5041a0bac2598345043a062c0e58355097a10d426b84830b7e152c381894705f903e6172823504ca08d41e982eb068a0bcc169821d084603e41a98355038a062c0e540f9897612f4268849f06ba030402680df83ba1baa03fc07f01be0a64185820101c3079444581aa81bf01fc172821d04b2037c3be80e104d60c24195848d11ee08f40d484790706012c07d81270b5e15bc2da85cd07be11fc25c85d7049210d4206878a81c301fc172830f0efa03e447b848b05ca0c3c04a837f01c103e604d877d0466079402681c308f2051c1d340df80fe087406f826b061203e447b838307d60bbc0d48103022a16cc2b7847b095503e61de82390355037e03f82e5061e025412c821d02520bec03f82e5043a0964187809b012a04a419f828f04660fac06f820b052a03e219fc1e5009a070c0a382fb8b6615bc2da85b107b61f72105c2e50efa0f94119801103ca1bac026412985ca1df203fc07f05321c6c0f283bd034901fe03f826b047e0ed442483bd067e02dc0d440f9825200da03fc41b0706096410e807f047e082c17d83dd07c603e4190848e81f303e40e681db05de0ddc21d83ab0df61d4c2e885a3095219dc36786cb0d3210dc2c140f9838603e40d2443b85de0ddc36286c10cde1a4435f8499086e060421d8504891f171c2b785d70b6a17341ca840d10a21392228c8a90dae1f3a17dc07f08360e0c17d8011052a1354247431588a21ad217dc07f04b2082c19084a280ff0ed41de851707a20f5c12c821d04aa11e4169807e831707040a484e1062a111a03fc2fb035201fc0c542fb85f611fc35e42fb88fe0ae20c5c2fb0d9e1af40c586a685f70ae417d86af0d36062e162824903150bee17d85590abe1dec2a5831d05ee010417e40e181c2126a28bc517084b0f4c12a834509aa0ed410e8479084a09741bf83550e2200da28bc2590a2e0ef40d281cd043a09541a28429090616e42df872f0e7e152c0c2857f0a05145e1de8235041d106e147879503ca0ef40e181c5035603140388147083514560d4847901f6069a286c10f05aa1cd2282c5a30895095619087b9056a0952281c6bd0d9e20cc35344f18d6613b435e41858d6e1394356407b80f60042070c0e101ba0d720b2c18502c9138e34684e50d1d0bf635088b905fa0982270c4bd093e0d7226dc6590cd622ec34644d78d4a1aec36682c504921edc1e744d587020972265c075002112de0968036894f12f424f83588947087417482e6823b04740d2449f8566218a24ec6bd0f4a1a9a24dc011091f04bc01b448b91ee08f414c83588913043c344445f8312117a223c381006d03461b080d106e50b9e22382e70d561abc3e186ac85cf111c173845109da1b243e186cc890f1b2435286cd0d760db4368432186fa0c82242c0f103d204f223ec69d0d6e0d0435c44718d0a11ae2ca868286930d2434244638d961a9c35e89190d9d114e25586c488770ddc21d44518d5613b436144478b0a)) (q (ReplayFast.packedGroup 6 0x1ad434886c105aa227c35f80430082173c36086bf093204542e885d30b4e166c2bc83490ace11fc32085fb05de0fac23a804f06f2063c1f74019864a0f94011840d0032173c250849900861a4a00cc40d072a16042ae80450756018c34786150c6200643f84063881a16043fb855d0b3e018c084866d0cb6019e19d874a80c7159c2ae858105aa11fc17c808d05b623f403340238d721a5419880230b9e1eec363402388fe192431086030b02157428e856709ce13942cf88af011a0b6c11082230cbe1a8c19d849507c62324031867306f606b401143e58d1a1aac357887507c90fbe23f831911ba01aa1f2c6a908fe0f921f5c6c10d7e227c43481978e32035a033c1d3081a14b402283d10baa065c274806687cb1b8c2e784e70e0a1ab2148c05901860d6c1b082910b9602ec0e48283001e052a192c23f098a05a422387be851b1cbc39f832509c907be26081ef01e20a321f0c23f006d06ce21b81b287bf10dc35643dd87c6124216cc8af02221364046c08d05f1044620881110e3908a605582ae80cb0b54114401580ca0052010c1af0041032645880c883bf077c1e241bf86ca06fa079c47f01e5045624c8114802b005416c43db88f613fa121c3b10485038602580e085bf0e7416f43bd88fe1dd2109c49904250ede1b283bc850f0a1c494402b82c600aa1d7c4d906661b6a077c2d50f520e241c8837b01dd006e479801a874f02343f8406780ca019c0fc434b811a15821a4c37b01ce0e32199c43907950c56366864d0c461b0c1fd83d085e70a4c21742078d261a2c0d9c3fb064504de17087d88237046c103400983660022066c3330676097204fc2f305e2089c09b407780ee033404f43018d6a19fc347866d05821ada16bc6650b0619e2002c36901e200140b084ae85330cec24942958d0a19ec1a4834b0d0505ee23f817a85171ae435786c1032a1a8a030c0610cc50a26356869b06da1aa2134c9110791069e26581a6836b06d4250425d8d7a0b5436786a7045309241628546814b126c07b80a509e9042635c869d02121aa2113c0f70021082e3a9873f0b190546172836502a1076621383690959075e38480368033023400c41138aa2146c08941cf868a231c35d41bf874e0ef20ddc2b50566086c008415580b6016422040d7873a0fba05ec4410979018635986bd0f561a2200ec01d04ba0e04145806108ae035c05e4061883a0182092c2f304d101862608298803b007412e801f00bd007612e805f087e120400e825d0d920df41a2838106ea1b44361812503e20554030828a82ab159435d88c90d61049634b86d10d861b242018499068a1a1c37085cf09ce242433a86bb07c21a941248758803b0074028c4c900a212ea087c4c910d504063dd86bc803b007412e805187020a2a00ec2ef08f6110c26083df06ea0df400e8061090616e42df85b70b821cfc381877b0af222c4080825b07c2043c02886b311921af2028c4990f7617ec30e86ab0d220c5435a82df05aa075c1c4857f09420aa4144815500a1043e23d84830b8215e42db877b0b7e1c0c2dc875305de1afc36586930d5a19c435b83af05aa06ec114410188f6120c2db877b0b721cfc14a82d701370f6c34f406186fa0e041bf845700fe11641728479099a086401b82c904820a7c04d81e5026900761ef837d06ea1304177847b0886007424185b90b7e16dc2e087530e061dec2bc88b100c2096c080810f0c161b1434c86b30d121af41db82d500e606fa087c47b090616e439f87bb08f6120c09285b882031b2c1ee868280c311ec24181010b7100761ef837d07020dfc1ba84c105de0bd43ee85b90b6e17043a9873f0ef615e41f2825b07c2007412d82f500c21b14348868109321e72030c37d06ea11ec3dd860b0ca21a6434486bd0cee082c039806108a610140e782270a8623c401c401d915a1d4c177847b0d7e1b2c34186450bfe1a4c33886b70602106400e810f039e105c0ec43e5896e0faa1efc45509790b5e3dd86b30d4e088c16b410185de049408086cb0d0619141eec61f0bfe1a4c09d86ac824b17ec320861d0d8a1aac348813b0d01040639f87530f76182c31286510d661a9c0928689080e04021edc6ab04ca1ad21ebc2650d6509b6023826c8137026c0264229916208a420c81bf855206fa042c703087216ea00cc08500310f561b287d0837306bc3a9872f0eaa06e438e87a905b6006423988c487a30e5438e8019075507460e8820087770eec100429b85e20bcc14d41d983b215021dcc3370579014627984d900a2155407383b8878b03040e2420380fe0a7a09ac145038504361b28135095a043410180cf04ce24b21dec2e506190eee0f1811c824b1b1435386b30446049204dc20105ca09b404d843287730b1c1c843b78d66089416b43b5804e0f32102c15704090ebe112841707550e9e496833711c50e7e04a892c86e701ac1e443538d8e22e4224433f866e0c4a0d4c3c503520e8c1d284ca867b0e7c1e4431385ca1b4a17ec2fd040223d2136c2e5013609b2187c3bb00fd0c1613b81c485fb08043c840d781ae0edc1d283a305d20b9c062801085d3078c0d242e7926a072a06bc25d06fe0e0406b84c90515035e1d1808f018a05640e281f30092035c0afc283070502f603f83c505ce01fc1e283d502be02f2106c20d077105a61bf816885cf) (ReplayFast.packedGroup 6 0x1c9a041c6c50d3e0d0435f400583ce12fc2588005034901b60d081c880c323242b385770711015e23c82f1034d001e3008006805f107c43d40258d9e1a9c13a86ca800f000c00383a3074a023c26580c501c20b9a003c003000e11e447282cf05a60bc404f8227014a046c430837f061e12f40d4843507f2009434a8693004f09d4345402588fe03cc2c884e709fa169418e82f70492160c3344019808e048c05c401783ca0f14026400787b207d2001c01900061aa4347867f02161af419286b70d7211f408a88610b9e0e6432d40038006001c1928695086e1a4a003c0190006042c21a847f005e005c003806d03a60b5425e837506fe0e0401b8539047e02fc36388610afe0bdc42785ce800f10dc34182d508fe00942b38435000e0c6a012c4350aee173c0218445000e0e2200bc435002e1b3c11f84c50e2605a42234017886e1b2a001c0190006173c00b810b0d321a4c19285950d29006e0ac814a802f006408580030b9e018400c810b0036000c2e785a5005e005c124847f05aa00940e984a508d20bb41de40258cee24fc30086ce802f006400d80030b9e16942bb8535005e020c0e984a5069211a42368057004a005c05f88610c021a8a00bc05703a602cc2758016804b04cc32a401780d20b54013847f035a06041a58561089a005c16884d9066613bc2c980250a4204e2041c10b0cee020c33180cb03021f340e680130389006e00d80030b9e0064085806180da11ac344401b805e006c16a824908fe0bb40304081858a0202030c24908fe0f3a00dc02f0032000c2e780610035020e43086a6810307b422640618216218435381d30afe1a8200dc47f00361564390806e8037042c06c85910a1e021c0e9859f0afe1972001c02f00321574273800300c219e430a85e908fe138c16d860107421a5426985190a7e053c16d806105aa023423f83a9027a006c16185ab0af203ba030c47f04960cf2001c081005e0064030855d09ca1fc42f2861309ce159c426847f0752042407586650742000c32b886109ee19ea001c0ed0106000c12488a48007134c29f800300360b0c37b85aa80c30064085817b00c2139c2b3886109ee1a9a030c55d00c105ee0408019005e157416d82d508fe159c47e84e50ee2139c0598109027a053e12483ce827b0ea41d0800282672184334410988fe092c10483c881d7139c06cc47f00df0dbc03740cb864a1b3a05fc65f047e13140b4806304bd020603680190102139c2b3860110c20bdc3fd40818032157401787450216142c04080878116198a040c4e70aba11fc2cf82db0cbe189c11f84c5074205a432e825f073a0b7c06c837280db1a1411f84c502d2018c470402f803200bc2e781090d1a19f4085813d0d6500be08483df00321a34084867d068e042c35980eb005e0dec1bc852b0c3218dc2f8806d0cb22184144406d80da074c0d780ed010204cc0be81ed0db615c404385130baa02fc0654133889614dc0fc406f853611e2017c10b01d61a3435981d309ce159c037869b005e19ac2c185ad09d2218426d40eb8d660ff4356402f89ce159c037810b0d66074c099802f01d60e342ba873f027b0454356413389ce11fc0bf841510fe11a41e5410b897e04f40ec821e805f00bc059c41300db0b0c0368448805f04cc34d850b0c6e17c426c84ef005e218432c81af01da02ca084c3250d5d033601b8063870212ea02ac7530e5e0b62011c08b0a222322010c90d0fed006600c8325097e018c1fc82ef00421afc35a86910d8210dc23f82750d3e033433785830b4a139c1e54021803212fc03183f9064a0084085867f0cfa1a1423f802305ae169427385ba8047042c0bd83dd0cf5008600c84bf00c60fe4192802300421a3c34a869308fe10dc02a8667105a15f439085ba80cb156c47240558d2a1a4c21b817b019a1a2a010c02305de12fc01086b90d6e06cc10a869d07ba0c02010c02305de00842bb85a500ca0152066c4bf07b9019625f810900ca033433486a1086e0b02066c2990199019625f8064821304242b94027804e20f2032c0650692033424b85ed0c2e053c35040cd869211fc0c285590abe1c8437d8085076a1d7c08880cd0cba10dc0208448830b1d143d5865d0c22053e21b844b089205fc0be804080ab0bbc25f80550d8d04261ba817b086a20d202ac2d5032a042433987f70afa16142c387210ef61ce4298808d05b619cc23f86490c42180c16a82fb044a088415482df00aa1b6c2aa80e706f60b1c1c5410987ba0a2a010c2ef097e16042ae850b0a56159c273810905aa1d1425f847f075623f411180210e0a1a82010c2230fee0f7401082990ca904262ae85810fee19cc3d5828b092e197a011c4bf0d5e1ab421b80230612169422483dd03090336076853c80c712b414084ae8047139c35486ad123210dc34d83dd0611006619280190cfe19e434086890d0a184c316868308e2042c0db814e80330c941a380190d7a1acc34c860b0c4a194436286cf05aa11fc1ca825d0d960ddc01184370b321694460844b089205fc0be82bf00820dec131883f09f600e412585250aa209ec1f9814300020f2c3bc83d0808311fc16a82d1011a156439087048047139c295850b0aba160412d86c50d9e0e54312860b0d960e6c41686df043a19dc010824507c6198c066890480330c941a383e50032))) (q (q (ReplayFast.packedGroup 6 0xf41b1820106ce001417281dd03061ee40928021086a033421a80bf0e1600441d182310376015c01b83ed0fba047c2dc85bf02ca1cfc2d383f90171033635386cf058a1f742df85c10b4e15e449e839102f2038c0fd403d800a0134100836300fe060c1b2812503ba0e1425e81c3060a067421a8441028e0d4415a8011007a02fe1bb87dd0b7216fc39f85a70173128424c835280ff0134100807f000a02ce25e8159012f10fc21e80c3006d01fe004804d06ca01fa026c04d05ca00141ac835b018600dc15984bc8127070406d84b28107130c0a8407f89a2001425d404d800a00a602c805d055d00160028009003a013402f837f087e00a2018c69700620924364839d0da2126434386e10b9e139c1e6404d85ca02fc45f8383009a08c43858010809b0b9406684788077030406981c4800b0b2403f838106fe0df401d8093061e22fc118823904ce0e0c060804d012e046401b8149074a037c1e081c30106001204bc5b10bae17342d7836d0b69024e03f803b05ca1c2c1be800906fe095c1c0809309a2022425c4093925a0b9418683430126004404780b2807701fc155837d00120b94385803b043a22fc11883830b62175c2e685b3060616ba01dc2e5125a0c341a18097012600ec008407f80120df41ba80d506ca02e403f87dd0b7e1704381857908c60e2424c88b881ab0c1c05f80cd8422133205fc00906fa0b9418682b1068502e636486cd0d860fec05ac6a50d761b2413a86cc81670b9410d835704fe0c1204ec46907e50266260810c80ff0ddc03f86a50d9a202c368407f8fba16e439f84a10d9e0dac3534043812a009a01dc15b096600ec02240318d921b0c20186d0805308041b1834d028a061c16680b3038d009e0d581e302ae0722012c2e5076e0c3404e82c902490026172800906fa009406a8228804b00241be82a706560b9423c821704a9002600488810172131425f842b00120a7419a82e5092a01fc18682c9097a11e407f87ea801302e425f8009098a1b3c35382c50d7a092423f80b50d321b2c2318025037a10dc1ce84e706ee087413485a5006200a449f893d0cee05e41ec80cb027e048402140098012009a021c043023e04fc0ae83c680870b9417e4009817212fc05a82e500b6031409281c506fe0b240048267073d00c61728339092a0c3c188809300b5009e05a80b9098a009c25f837700620ce404c8495052a0fa402185cf0ba2139c2d380cb097a10d41a980f30d7221a434e4031816a02e42628027097e0b9405f82950062032c25e880302aa02b2065c37f070212da018c1d306ee00c406587cf0dc21974338846d035e1712065c5cf0ba224242d386730cd221a433840bf85ca11e42ad80ff002208640b8812d00be0eec1ac4031870e00c204cc33905ca0af404c81d106720c4c03f8494804f1a5434983fd004d02e605c837f0975009e34a80270d2502e606680b9097102ee12381c6817301640444027804e1a3a05ac0b9016a131c0a987648173041c48a80b786fa228205ac4c700c502a606180a8816700ac22e40ab814a172c0af40a980b2006e00d81ca814b01242d4409f86ba0da4078821f028e0722041c1e50dce10c203cc27f053d01be121822d002101b609a804c80c3113c0a4814504d60042004c47900b60e8c062838305060564004405b811e11e202bc3c302c20efa004c04903e5000e001837d00120cbc190825109761314010806e80630ddc03086c08013000c1be89150f7e0022010c1550dfd0026001837d014a027c17584bd08f2029c21a8393006201b4004805b00de0acc1bb808308420d6402b85cb0042074c0e18141042501be1be82ae80b7016c148403180060df40538031097a10d405281250976027c095812d015600dc1bb820d04a602ec246818d027e040c041871d00de1bec23285d1094201e4359406f8e3a1de403740a586fa140204fc00305d608ec23c40798d8a1b3c3538395064501b61758479014e02a427a80fb00220e8c28a820500ee01b2004c6b30cc601e434486c50cee1a9c239800880cf0d8405a835a80af1a34103869480431a0c36380210ce10116259829f043d00ee13f821e800f0bac193803b06b100160b181f28007000c00284cf00ad001600184c70315000e1a380030326001c354868f064a1ae403386b5072a1adc0028377042a1af40808499036a173c2e882dd05860afc2c085a70b360884022858309d6035c38b827b01ea044a033c00702161adc35e84990d1e0ea41a386b908fa0ff41a0859510c217442e9865b0b3615e407680d7071a09e41ba82a50e32049c169870b08f20d841d180c50b99001e192800680af05a403183e0800f001c001800506ee019c02b868d0d561abc35686b30cd610dc2c181f10b450186348866f0d8a1afc0c08499086e21fa02bc0070006001421580570016003c07e80f701fe1e4c05284790396083c27a837f04fa0d3c05b84bd092a0ab410140578006019c00380050856069c02b8131043208440bb8173097a070c0e58375069a079414f82bb08fe0182033c09f0256019a04fc003000e001435586af0d5a1acc23f84370416162c037406788fe000c00380668107020c3604087889e09ac2d84067825a019c0a5815705d1019e002837705de072c17184b700260dfc1d884bd08f210d4033828b01060c8c35086a70932) (ReplayFast.packedGroup 6 0x110c009863b0cfe1a3c01881b10ee5004e009812d05fd004e1bf80070056004c002801f06ea0df4014801d0b7216dc3bd802d051d004e009808e806317d430d867f0d1e04ec35e402d86fa0dd416a849d09320a32015c007003e0df41a2802b0d7600c4352402b800a001c00f837506fa04b417f85b90b6e1cfc3bd828f013607c408083d70d4d00a635886a9063e1a6a012c43f018a1d940e2816f03ca0b2c22e802b05260e0a009c00d000a031400f80ab0389001e00280030052001c0098381005a11e401281f6805b0dd4002837d0d761ac436686c9073a0d14004873f0ea61b0c1fd87bb075a1e8c368402986fa0d1401186b7002a1ae2013c5950d79009606287650e9213440a94023800a0dd41be87dd0b6e1dec1a280530fba16fc38186ad0e0a1aba009c0130d921a1c34b80070d9a10dc1ce80050d620dd41be86bb04c60b541a28167068e20fc00480010046198423c80a3011d00262b288c880031b3436183fb086e193430387530b2e0c54039860f000200e427d85510a4a050c004401386fa00141ba80130d5e1ae434a86850ff21e22009c00506ea0df43ee85b70ef6004c1be8021868a00563ee85bf0e061c12009c6ad00a61ada004c02100fe229a003c3550e220ec2002c00904020014059800680130b94002835b000e025c25e800580260024002823700c900260098007000a009c1e98015073e025410080090049009e0328012802b0b241bf8381002600dc0068007013200140628383038a0a0c1658293047a0292009c005002a08cc115801307020dfc024402582460f1a00ac013000a0cfc05b401387020dfc01b8013000a08ac097801080270b2401d8004801300ac0d14007800e00140098009046e09b4019836500ad0026009800700120b9402680250d921b343618015043a01d40168004802b002401286c90d861b341fd8013000e001412d82f5068e0054368843703e2168c22482bf005100961728013009a001c0028025045608cc01a8377007a0804185802703560314081811708c215ba01ec005046608ac172806d06b100d60098005000e00b61728365077200b2012c013007a08041b18035004a0314021403583c61baa012c013007a08040f18135004a00240038005067e00dc1218011042e12f4156811d006900f601e800700260b941ac835b01861f742dc859700b6012c0f1806102da01b623784bc80c301840e1405b85ca0d6c061835904f224b41cf8377001201c413e805b0142076c0cf405b84d616d404385d70932035a01ec00700260056002833f0059004e0038005002a08dc009836500670b9423c8125011d00a624c83970b2a0b742e8859b007a1c52009c2e506b6113c0608012804b030c0ac4015800a0b9400a822b099a11e200ac007000a005425e806502aa009419480ac802b001c0028009066e005425e8441056a0ab401940158052001e164800705ca00540028237073e016a02bc15b04b100fe0ba84b8802b001c0028237125a0b9446c833711c61c2c00d8005000e08dc0b98014804302741fa40158eca015a003c009000e1b2436686c3072e005410e807d007e00560108009000e017c0b386c30d9a1b24311860706ea001419f8661002a08041b2814d0da21eec2e9857907120e3407480e505a1005600a80218012001c36486c30d9a0e5c010821d00da01f61b280758da2126416e406d804200fe45f8005046608ac10e8009000e1b24361838106fe0e0c2d980a1039a087c22886d080430b2400480070d921b0c1be803f0da2008421a834503e2162c2dd402180121b34368802100121b0c1fd806d00ea0012010c009004101d60ef801280db12641cb8765070603140a08279038a0fdc0e6859b0ba21f3a01fc05f000a0b941db892f037e0cdc1af82b905e612cc03a8246800f0e041bf8007006d00f601f854f050d001e002838106fe0b94003803d045608cc45f806d05920d7a036c07d009300440f280a0807b0b24003801586fa001419f803c800f0b2400381750eca001c1778005096a00541c0837f00da08741158233002202840e68277009216e425b82fe80930ddc3a9873f07560dc402486bf0d820454348407f85460a1a036c00702ea001402bc2e5061a24b419b88e3017500561b283d5095a12c400a8163085d001e1648006806709bc138803307cd01361c98478806b0f9c01a8272800f0e041bf8037000e01340f281c3028a005a026c37d05ca00141dc8233007b0e7c4504007800e00f413b83c500d900ee496803b002500f601e800480931a0c34288970d1100f6119804b00920b94401824e800f0024003802189a212e2009c2e5061a02c449640078026001412c84b3043e07a40f58233049e001c497800b0995004e1be800505ca10ac43980210772004c3a4402187020dfc0028007002a0a0c10f838301f100561728233052606fc1af4007801a08ac12781bf0571001600480210d4a1b2400286d1093201fc02886cd058a10dc1fe81b4800b0084002800905ca0d940a884c106b6020c34b8015000e0cb4016c2e506ca0d641ad80c1012612f439e849f11c624ba00ac6a50d9a1b2421b82c506ca0e74326862305ca0d1435d80b50492246420083ff04d21644273854d0af21694130893d127e08740be8015048224bc1c788db11c60dec057802c804301fc004804d06ca)) (q (ReplayFast.packedGroup 5 0xd140108709002212f421a801f0d0a005c3c44021800e004400ec4bd1096110200ac3450022001c25e8435003e005433f868f0d6e07fc00bc5bf0e06251a00ac345002e00543494017800a0d140088443000e12f400f84350fba16fc2d380690b721cbc22082a1055a0acc01086ad0bfe187c34181b1074e007400b83f9004a008c1d8809f069e12cc022821f050a08d404086a0804b1f742dc872f074e0b5430f85ff0b7e1c0c3a982ef0d7e044445783ae804711e40688360803f079c39e81a501fa055c0a5401d8e8e17042bc83488033018c0eb401780d21d142258449124207b2009c6b70d721f743a0802680131b4436484990c9a188c18b86cd002e0ecc2ca83fd06f20dec2e884df0b36154414380d680031b3421b864d0c46181c16a86c307f600041bd83790db601542d18449089605fc0204001873a1b3421b82d5062e0d1441f80090e5e0234000401180b2017404484bd000f017c0028003000e0df41ba8005068a004c0088051002f1b2436886b10d761b342ca873f0011004e0038017087e13240c4801d052e004a00bc37d002e1adc00386b90fba16e439f8011004d005e003810f0045004e13b81fc8023130c0f0803f0385001e003823f0022096c1be8345000e0074002844302ce0dd400f80130c46193436486bb0d2e1ac4368839d05aa126400c8687002e1b0c3dd85cf0ba615742b38579115e23a41c48349049a154a00cc6bb0c9a181c1a2879d0b9e174c2b381cf0af200a44744013800e007c008801d06fa004c35b868f0d7a1264012867f002e006435a402583620ada009c005000e007c008801d06ea004c00b87dd0ff21ab435986ab00331f740f885b8802f0094047802f0032005a009c01301960bfa009c00506ea001c221837d068a007c3fc8012805306440c7834900d5004e2f886370c321ab4441868d0cfa1acc0e981b10f1212641ed85b90b6e170c3a6840b08121d543bd84e910e2137427d84f30a0e149c00984f9063206440c7824b09a5004e23982e1026e06640cd8105012203b40b54011800e004c0f7837d02ce0dd401480110c0e188c36486bb0d2e1a943688265093215942b3873f0aee12941a481d501910046003801303de0df40b38375002217d430d86b70d1e1a7435e84990fba16e42e0873f0af212941c681d501ce0322008c0290026001400381ef06fa00741bf837505aa00ac08d81730eca070c0e5808f002207941a6878f083e08bc03c402b8fba16e42db873f0ef60a3c24e87bb013500a6002837d06ea00a2009c00706fa0dd40028029003e004c36486bb0d4a1b440948265112a15fa009c005000e007c1ba837d0052) (q (ReplayFast.packedGroup 4 0x11c0678826800b03f40028892800f070c002c1cb019e000e00280dd0005001603d80dd001a031a001c00b018d00060028003000a004c35880010022001c25e84bb086a003c36886c90932002421e86cd09a216541fe839d014e173c2e886610aba139c2cd83f10282070c0ed86870f52119c4a3400f897a0014358864d0c460bac3de80150d921a5c366801d05660d641b080f1014e003c33080770d8603841fd8687011606e4284401589820062009c0090002001c00784bd086a007a007c2eb097a0acc011400980020bac0088007006e030c054800f00cd00060098015000200141a3834500a21b4436486bb0d9a0ecc0048595009e17442cd8085002d004e00a8001000e12ec2648013002a001c25d84c9097a000421a801f0fba001c0928011097a1104047843508f616e42df873f0e06008407983cb00de11a42b18892804311ec4a386ca803f11ec17787b4802f12641a083fd032d00560008011000e12f425d84d1087a00dc05480c30b1d000600387bd002a00140088007097a212c00f8687017a0ab415984350d621a5c1a38001004611dc1d8809f01820d3c0ad8045061e03dc1e040018d9a1b2435d83450d8600041fd817d089616942738704802b001c00a8021004a005c42586b8804b212c34a402190961b1a00bc015000e) (ReplayFast.packedGroup 0 0x600040b9800680070004002801b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1850364 : (runProg 6 (evenMask 217) (s1850364,get4 s1850364 0) p1850364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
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
  intro h44 h46 h48 h51 h52 h58 h64 h91 h92 h93 h115 h117 h122 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u95 := (R u127 (R u93 (R u91 Z1573 91) 93) 127)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u125 := (R u127 (R u121 (R u93 Z3144 93) 121) 127)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u93 (R u91 Z1255 91) 93) 121)
  have u83 := (R (R (R (R u91 (R Z1370 u89 89) 91) u92 92) u95 95) u123 123)
  have u75 := (R (R (R (R u91 (R Z1371 u89 89) 91) u92 92) u95 95) u123 123)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u11 := (R u75 Z474 75)
  have u19 := (R u83 Z898 83)
  have good : Claims4 f s1850364 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1638 u92 92) u95 95),Z2757,(R Z3930 u117 117)⟩,⟨Z424,Z1889,Z3052,Z4056⟩,⟨(R u65 Z837 65),Z2145,Z3384,(R u65 Z837 65)⟩,⟨Z1181,(R u127 Z2424 127),Z3778,Z1181⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1701,Z2792,Z3971⟩,⟨Z472,Z1958,(R (R (R Z3179 u46 46) u58 58) u64 64),(R Z4108 u117 117)⟩,⟨Z886,Z2197,Z3515,Z886⟩,⟨Z1312,(R u57 (R u51 Z2503 51) 57),Z3826,Z1312⟩⟩,⟨⟨(R u70 Z274 70),Z1744,(R (R Z2855 u115 115) u117 117),Z4001⟩,⟨(R u93 Z616 93),(R u48 Z2022 48),(R u127 Z3292 127),Z4149⟩,⟨Z1004,(R Z2272 u112 112),Z3635,Z1004⟩,⟨(R u93 Z1462 93),(R Z2589 u122 122),Z3863,(R u93 Z1462 93)⟩⟩,⟨⟨Z315,(R (R Z1820 u44 44) u52 52),Z2910,Z4029⟩,⟨(R u75 (R u71 Z730 71) 75),(R u57 Z2080 57),Z3331,(R u75 (R u71 Z730 71) 75)⟩,⟨(R u70 Z1102 70),(R Z2328 u125 125),Z3713,(R u70 Z1102 70)⟩,⟨(R u93 Z1511 93),Z2692,Z3904,(R u93 Z1511 93)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u1 Z1650 1),Z2761,Z3934⟩,⟨Z434,(R u6 Z1918 6),(R (R (R Z3076 u44 44) u52 52) u58 58),Z4061⟩,⟨Z854,Z2158,Z3433,Z854⟩,⟨Z1198,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3784,Z1198⟩⟩,⟨⟨Z141,Z1716,Z2797,Z3980⟩,⟨(R u91 (R u75 Z516 75) 91),(R u7 Z1978 7),(R (R (R Z3184 u46 46) u58 58) u64 64),Z4113⟩,⟨(R u83 Z925 83),Z2251,Z3564,(R u83 Z925 83)⟩,⟨(R (R (R Z1319 u89 89) u92 92) u122 122),Z2541,Z3830,(R (R (R Z1319 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u70 Z278 70),(R u51 Z1754 51),(R (R Z2880 u52 52) u64 64),Z4007⟩,⟨(R u6 Z647 6),Z2043,(R u127 Z3299 127),(R Z4159 u117 117)⟩,⟨(R u93 Z1041 93),(R Z2299 u46 46),Z3654,(R u93 Z1041 93)⟩,⟨(R (R u93 (R Z1479 u89 89) 93) u125 125),(R (R u51 Z2615 51) u52 52),Z3873,(R (R u93 (R Z1479 u89 89) 93) u125 125)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1828,(R u57 Z2923 57),Z4036⟩,⟨(R u48 Z752 48),(R u121 Z2100 121),Z3339,(R u48 Z752 48)⟩,⟨(R u7 Z1113 7),Z2363,Z3721,(R u7 Z1113 7)⟩,⟨(R u93 Z1516 93),(R Z2696 u115 115),Z3913,(R u93 Z1516 93)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u65 Z1676 65),Z2766,Z3943⟩,⟨Z443,(R u70 Z1940 70),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4095⟩,⟨Z863,(R Z2167 u122 122),Z3439,Z863⟩,⟨(R u57 Z1226 57),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3791,(R u57 Z1226 57)⟩⟩,⟨⟨Z164,Z1727,(R Z2803 u117 117),Z3989⟩,⟨(R (R Z550 u11 11) u44 44),(R u71 Z1999 71),(R (R Z3207 u122 122) u125 125),Z4120⟩,⟨(R (R u83 (R Z947 u67 67) 83) u115 115),Z2258,Z3570,(R (R u83 (R Z947 u67 67) 83) u115 115)⟩,⟨Z1388,(R (R Z2567 u52 52) u58 58),Z3835,Z1388⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1777,Z2886,Z4011⟩,⟨(R u70 Z668 70),(R Z2062 u112 112),(R Z3316 u112 112),Z4165⟩,⟨(R u6 Z1073 6),Z2311,Z3670,(R u6 Z1073 6)⟩,⟨Z1493,Z2684,Z3877,Z1493⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1847,(R u57 Z2927 57),(R Z4043 u117 117)⟩,⟨(R Z787 u112 112),(R u121 Z2107 121),Z3353,(R Z787 u112 112)⟩,⟨(R u83 (R u71 Z1142 71) 83),(R Z2379 u112 112),Z3756,(R u83 (R u71 Z1142 71) 83)⟩,⟨Z1526,Z2722,Z3917,Z1526⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u65 Z1685 65),Z2771,Z3957⟩,⟨Z463,(R u70 Z1949 70),(R u57 Z3110 57),Z4100⟩,⟨Z878,(R Z2191 u44 44),Z3469,Z878⟩,⟨(R Z1291 u58 58),(R u57 Z2496 57),Z3805,(R Z1291 u58 58)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1736,(R u51 Z2813 51),Z3994⟩,⟨(R u75 Z560 75),Z2005,(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),Z4128⟩,⟨(R (R Z976 u19 19) u52 52),Z2265,Z3618,(R (R Z976 u19 19) u52 52)⟩,⟨Z1392,Z2573,Z3859,Z1392⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1798 u67 67) u115 115),Z2902,Z4021⟩,⟨Z686,(R u57 Z2072 57),Z3320,Z686⟩,⟨(R u70 Z1091 70),(R Z2323 u125 125),Z3707,(R u70 Z1091 70)⟩,⟨Z1500,Z2688,Z3897,Z1500⟩⟩,⟨⟨(R u65 Z403 65),Z1852,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),Z4050⟩,⟨(R u65 Z824 65),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3376,(R u65 Z824 65)⟩,⟨Z1163,(R u48 Z2387 48),Z3762,Z1163⟩,⟨(R Z1613 u64 64),Z2753,Z3922,(R Z1613 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1639 u92 92),Z2758,Z3931⟩,⟨Z425,(R (R Z1901 u69 69) u117 117),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),(R Z4058 u117 117)⟩,⟨Z845,Z2147,Z3390,Z845⟩,⟨Z1186,(R u127 Z2425 127),Z3780,Z1186⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1707,Z2793,Z3973⟩,⟨(R u91 (R u75 Z503 75) 91),(R u7 Z1971 7),(R (R Z3180 u58 58) u64 64),Z4109⟩,⟨Z889,(R u75 Z2203 75),Z3519,Z889⟩,⟨(R (R Z1316 u89 89) u92 92),(R u121 Z2522 121),Z3827,(R (R Z1316 u89 89) u92 92)⟩⟩,⟨⟨(R u70 Z275 70),Z1745,Z2859,Z4002⟩,⟨(R u93 Z622 93),(R u48 Z2025 48),(R u127 Z3294 127),Z4150⟩,⟨(R (R Z1025 u5 5) u29 29),(R Z2274 u112 112),Z3641,(R (R Z1025 u5 5) u29 29)⟩,⟨(R (R (R u93 (R Z1476 u89 89) 93) u95 95) u125 125),(R Z2591 u122 122),Z3864,(R (R (R u93 (R Z1476 u89 89) 93) u95 95) u125 125)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z1823 u44 44) u52 52),Z2911,Z4030⟩,⟨Z739,(R u121 Z2093 121),Z3333,Z739⟩,⟨(R u70 Z1103 70),Z2360,Z3716,(R u70 Z1103 70)⟩,⟨(R u93 Z1512 93),Z2693,Z3906,(R u93 Z1512 93)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u65 Z1670 65),Z2762,Z3935⟩,⟨Z437,(R u6 Z1921 6),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4090⟩,⟨Z856,Z2161,Z3434,Z856⟩,⟨Z1207,(R u48 (R (R Z2457 u44 44) u46 46) 48),Z3786,Z1207⟩⟩,⟨⟨Z161,Z1721,(R Z2800 u117 117),Z3982⟩,⟨(R u91 (R u75 Z519 75) 91),(R u71 Z1993 71),Z3200,Z4116⟩,⟨(R u91 (R u83 Z926 83) 91),Z2252,Z3566,(R u91 (R u83 Z926 83) 91)⟩,⟨(R (R Z1320 u89 89) u122 122),(R (R Z2562 u52 52) u58 58),Z3831,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R u70 Z279 70),(R u51 Z1760 51),(R (R Z2881 u52 52) u64 64),Z4008⟩,⟨(R Z656 u46 46),Z2049,Z3301,(R Z4160 u117 117)⟩,⟨(R (R Z1053 u69 69) u117 117),Z2303,Z3656,(R (R Z1053 u69 69) u117 117)⟩,⟨(R (R (R u93 (R Z1480 u89 89) 93) u95 95) u125 125),(R (R u51 (R Z2616 u19 19) 51) u52 52),Z3874,(R (R (R u93 (R Z1480 u89 89) 93) u95 95) u125 125)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1839,(R u57 Z2924 57),Z4037⟩,⟨(R u48 Z755 48),(R u121 Z2102 121),Z3341,(R u48 Z755 48)⟩,⟨(R u7 Z1118 7),Z2365,Z3722,(R u7 Z1118 7)⟩,⟨(R u93 Z1517 93),(R Z2697 u115 115),Z3914,(R u93 Z1517 93)⟩⟩⟩,⟨⟨⟨Z35,(R u65 Z1679 65),Z2767,Z3947⟩,⟨Z451,(R u70 Z1941 70),(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z4097 u117 117)⟩,⟨Z866,(R Z2168 u122 122),Z3443,Z866⟩,⟨Z1269,Z2488,Z3792,Z1269⟩⟩,⟨⟨Z187,Z1730,(R Z2804 u117 117),Z3990⟩,⟨(R (R Z552 u11 11) u44 44),(R u71 Z2000 71),(R (R Z3209 u122 122) u125 125),Z4121⟩,⟨Z951,Z2259,Z3613,Z951⟩,⟨Z1389,Z2568,Z3837,Z1389⟩⟩,⟨⟨(R u71 Z301 71),Z1783,Z2887,Z4012⟩,⟨(R u70 Z676 70),Z2064,Z3317,(R u70 Z676 70)⟩,⟨(R u6 Z1076 6),Z2313,Z3689,(R u6 Z1076 6)⟩,⟨Z1494,Z2685,Z3878,Z1494⟩⟩,⟨⟨(R u1 Z373 1),Z1848,(R u57 Z2928 57),Z4044⟩,⟨(R Z789 u112 112),(R u121 Z2109 121),Z3372,(R Z789 u112 112)⟩,⟨(R u83 (R u71 Z1148 71) 83),(R Z2381 u112 112),Z3758,(R u83 (R u71 Z1148 71) 83)⟩,⟨Z1533,Z2723,Z3918,Z1533⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1687,Z2776,Z3959⟩,⟨Z466,(R u70 Z1950 70),(R u57 Z3111 57),Z4102⟩,⟨Z880,(R (R Z2193 u11 11) u44 44),Z3496,Z880⟩,⟨(R Z1292 u58 58),(R u57 Z2497 57),Z3806,(R Z1292 u58 58)⟩⟩,⟨⟨(R u70 Z271 70),Z1741,(R u51 Z2819 51),Z3995⟩,⟨(R Z579 u92 92),Z2011,(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),Z4129⟩,⟨(R Z977 u52 52),Z2269,Z3619,(R Z977 u52 52)⟩,⟨Z1393,Z2579,Z3860,Z1393⟩⟩,⟨⟨(R u71 Z312 71),Z1799,Z2907,Z4022⟩,⟨(R u75 (R u71 Z717 71) 75),(R u57 Z2074 57),Z3321,(R u75 (R u71 Z717 71) 75)⟩,⟨(R u70 Z1093 70),(R Z2325 u125 125),Z3708,(R u70 Z1093 70)⟩,⟨(R u93 Z1508 93),Z2689,Z3900,(R u93 Z1508 93)⟩⟩,⟨⟨(R u75 (R u65 Z405 65) 75),(R Z1874 u5 5),(R u57 (R u51 Z3001 51) 57),Z4051⟩,⟨(R u65 Z828 65),(R (R Z2141 u44 44) u58 58),Z3378,(R u65 Z828 65)⟩,⟨Z1170,(R u48 Z2389 48),Z3763,Z1170⟩,⟨(R (R Z1634 u92 92) u95 95),Z2754,Z3925,(R (R Z1634 u92 92) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u1 Z1644 1),Z2759,Z3932⟩,⟨Z431,Z1905,(R (R (R Z3074 u52 52) u58 58) u64 64),Z4059⟩,⟨Z847,Z2154,Z3415,Z847⟩,⟨Z1191,(R u127 Z2427 127),Z3782,Z1191⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1710,Z2794,Z3975⟩,⟨(R u91 (R u75 Z506 75) 91),(R u7 Z1973 7),(R (R (R Z3181 u46 46) u58 58) u64 64),Z4110⟩,⟨Z892,(R u75 Z2214 75),Z3524,Z892⟩,⟨(R (R (R Z1317 u89 89) u92 92) u122 122),(R u121 Z2523 121),Z3828,(R (R (R Z1317 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u70 Z276 70),Z1746,Z2862,(R Z4005 u117 117)⟩,⟨(R u93 Z625 93),(R u48 Z2028 48),(R u127 Z3295 127),Z4151⟩,⟨(R u93 Z1032 93),(R Z2275 u112 112),Z3652,(R u93 Z1032 93)⟩,⟨(R (R (R u93 (R Z1477 u89 89) 93) u95 95) u125 125),(R Z2592 u122 122),Z3866,(R (R (R u93 (R Z1477 u89 89) 93) u95 95) u125 125)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z1824 u44 44) u52 52),(R u57 Z2919 57),Z4032⟩,⟨(R u48 Z746 48),(R u121 Z2096 121),Z3335,(R u48 Z746 48)⟩,⟨Z1105,Z2361,Z3718,Z1105⟩,⟨(R u93 Z1513 93),(R Z2694 u115 115),Z3907,(R u93 Z1513 93)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u65 Z1673 65),Z2764,Z3936⟩,⟨Z440,(R u6 Z1924 6),Z3095,Z4091⟩,⟨Z858,(R Z2164 u122 122),Z3436,Z858⟩,⟨Z1213,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3787,Z1213⟩⟩,⟨⟨Z162,Z1722,(R Z2801 u117 117),Z3983⟩,⟨(R u75 (R Z522 u67 67) 75),(R u71 Z1994 71),(R (R Z3205 u122 122) u125 125),(R Z4118 u117 117)⟩,⟨(R u91 (R u83 Z929 83) 91),Z2253,Z3568,(R u91 (R u83 Z929 83) 91)⟩,⟨Z1386,(R (R Z2563 u52 52) u58 58),Z3832,Z1386⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u51 Z1763 51),(R (R Z2884 u52 52) u64 64),Z4009⟩,⟨(R u70 Z664 70),(R Z2059 u112 112),Z3303,Z4162⟩,⟨Z1057,Z2306,Z3658,Z1057⟩,⟨Z1481,(R (R u51 (R Z2618 u19 19) 51) u52 52),Z3875,Z1481⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1841,(R u57 Z2925 57),Z4038⟩,⟨(R u48 Z758 48),(R u121 Z2104 121),Z3351,(R u48 Z758 48)⟩,⟨(R u7 Z1120 7),Z2374,Z3724,(R u7 Z1120 7)⟩,⟨Z1520,(R Z2698 u115 115),Z3915,Z1520⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u65 Z1681 65),Z2768,Z3953⟩,⟨Z457,(R u70 Z1944 70),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4098⟩,⟨Z873,(R Z2169 u122 122),Z3445,Z873⟩,⟨Z1272,(R u57 (R u51 Z2490 51) 57),Z3801,Z1272⟩⟩,⟨⟨(R Z188 u67 67),Z1731,Z2806,Z3992⟩,⟨(R Z553 u44 44),(R u71 Z2003 71),(R u127 Z3245 127),Z4125⟩,⟨(R (R Z973 u19 19) u52 52),Z2263,Z3616,(R (R Z973 u19 19) u52 52)⟩,⟨Z1390,Z2570,Z3854,Z1390⟩⟩,⟨⟨(R u71 Z302 71),(R (R Z1795 u67 67) u115 115),Z2890,Z4015⟩,⟨(R u70 Z677 70),(R u57 Z2067 57),Z3318,(R u70 Z677 70)⟩,⟨(R u6 Z1077 6),Z2315,Z3690,(R u6 Z1077 6)⟩,⟨Z1496,Z2686,Z3879,Z1496⟩⟩,⟨⟨(R u75 (R u65 Z396 65) 75),Z1849,(R (R u57 Z2929 57) u58 58),Z4045⟩,⟨(R u1 Z798 1),Z2117,Z3373,(R u1 Z798 1)⟩,⟨(R u71 Z1152 71),Z2382,Z3759,(R u71 Z1152 71)⟩,⟨Z1587,Z2724,Z3919,Z1587⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1693,Z2790,Z3965⟩,⟨Z468,(R u70 Z1951 70),(R u57 Z3122 57),Z4103⟩,⟨Z882,(R (R Z2194 u11 11) u44 44),Z3510,Z882⟩,⟨(R Z1293 u58 58),(R u57 (R u51 Z2499 51) 57),Z3817,(R Z1293 u58 58)⟩⟩,⟨⟨(R u70 Z272 70),Z1742,(R u127 Z2840 127),Z3996⟩,⟨(R (R Z601 u5 5) u29 29),(R u48 Z2016 48),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),Z4130⟩,⟨(R u83 Z984 83),(R Z2270 u112 112),Z3620,(R u83 Z984 83)⟩,⟨Z1394,Z2583,Z3861,Z1394⟩⟩,⟨⟨(R u71 Z313 71),Z1800,Z2908,(R Z4027 u117 117)⟩,⟨(R u75 (R u71 Z723 71) 75),(R u57 Z2076 57),Z3327,(R u75 (R u71 Z723 71) 75)⟩,⟨(R u70 Z1099 70),(R Z2326 u125 125),Z3710,(R u70 Z1099 70)⟩,⟨(R u93 Z1509 93),Z2690,Z3901,(R u93 Z1509 93)⟩⟩,⟨⟨(R u65 Z412 65),Z1880,(R u57 Z3002 57),Z4052⟩,⟨(R u83 (R u65 Z830 65) 83),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3380,(R u83 (R u65 Z830 65) 83)⟩,⟨Z1172,(R u127 Z2420 127),Z3775,Z1172⟩,⟨(R (R Z1635 u92 92) u95 95),Z2755,Z3926,(R (R Z1635 u92 92) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u1 Z1647 1),Z2760,Z3933⟩,⟨Z433,(R u6 Z1912 6),(R (R (R Z3075 u44 44) u58 58) u64 64),Z4060⟩,⟨Z849,Z2156,Z3417,Z849⟩,⟨Z1193,(R Z2430 u112 112),Z3783,Z1193⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1715,Z2796,Z3979⟩,⟨(R u91 (R u75 Z510 75) 91),(R u7 Z1976 7),(R (R Z3183 u46 46) u58 58),Z4111⟩,⟨Z894,(R Z2217 u123 123),Z3550,Z894⟩,⟨(R (R (R Z1318 u89 89) u92 92) u122 122),(R (R Z2537 u115 115) u117 117),Z3829,(R (R (R Z1318 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u70 Z277 70),(R u51 Z1749 51),Z2863,(R Z4006 u117 117)⟩,⟨(R Z628 u69 69),Z2034,(R u127 Z3297 127),(R Z4158 u117 117)⟩,⟨(R u93 Z1035 93),Z2276,Z3653,(R u93 Z1035 93)⟩,⟨(R (R (R u93 Z1478 93) u95 95) u125 125),(R Z2593 u122 122),Z3868,(R (R (R u93 Z1478 93) u95 95) u125 125)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z1825 u44 44) u52 52),(R u57 Z2921 57),Z4035⟩,⟨(R u48 Z749 48),(R u121 Z2098 121),Z3337,(R u48 Z749 48)⟩,⟨Z1110,Z2362,Z3719,Z1110⟩,⟨(R u93 Z1514 93),(R Z2695 u115 115),Z3908,(R u93 Z1514 93)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u65 Z1675 65),Z2765,Z3940⟩,⟨Z442,(R u70 Z1938 70),(R (R Z3099 u122 122) u123 123),Z4092⟩,⟨Z860,(R Z2166 u122 122),Z3437,Z860⟩,⟨(R u57 Z1225 57),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3789,(R u57 Z1225 57)⟩⟩,⟨⟨Z163,Z1725,(R Z2802 u117 117),Z3984⟩,⟨Z527,(R u71 Z1997 71),(R (R Z3206 u122 122) u125 125),Z4119⟩,⟨(R u91 (R u83 Z935 83) 91),Z2257,Z3569,(R u91 (R u83 Z935 83) 91)⟩,⟨Z1387,(R (R Z2565 u52 52) u58 58),Z3833,Z1387⟩⟩,⟨⟨(R u7 Z297 7),Z1773,(R (R Z2885 u52 52) u64 64),Z4010⟩,⟨(R u70 Z667 70),(R Z2061 u112 112),Z3308,Z4163⟩,⟨(R u6 Z1060 6),Z2309,Z3661,(R u6 Z1060 6)⟩,⟨Z1492,(R (R u51 (R Z2619 u19 19) 51) u52 52),Z3876,Z1492⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1846,(R u57 Z2926 57),Z4041⟩,⟨Z760,(R u121 Z2106 121),Z3352,Z760⟩,⟨(R u71 Z1139 71),(R Z2377 u112 112),Z3733,(R u71 Z1139 71)⟩,⟨Z1525,Z2721,Z3916,Z1525⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u65 Z1682 65),Z2770,Z3955⟩,⟨Z460,(R u70 Z1947 70),(R (R Z3103 u92 92) u123 123),Z4099⟩,⟨Z876,Z2170,Z3458,Z876⟩,⟨Z1283,(R u57 Z2493 57),Z3803,Z1283⟩⟩,⟨⟨(R Z189 u67 67),Z1733,(R u51 Z2807 51),Z3993⟩,⟨(R u75 Z557 75),(R u71 Z2004 71),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z4127 u117 117)⟩,⟨(R (R Z975 u19 19) u52 52),Z2264,Z3617,(R (R Z975 u19 19) u52 52)⟩,⟨Z1391,Z2571,Z3858,Z1391⟩⟩,⟨⟨(R u71 Z303 71),(R (R Z1797 u67 67) u115 115),Z2896,Z4016⟩,⟨(R u70 Z679 70),(R u57 Z2070 57),Z3319,(R u70 Z679 70)⟩,⟨(R u70 Z1089 70),Z2317,Z3696,(R u70 Z1089 70)⟩,⟨Z1497,Z2687,Z3881,Z1497⟩⟩,⟨⟨(R u65 Z399 65),Z1851,(R u121 Z2942 121),Z4046⟩,⟨(R u83 (R u65 Z821 65) 83),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3375,(R u83 (R u65 Z821 65) 83)⟩,⟨(R u83 (R u71 Z1155 71) 83),(R u48 Z2383 48),Z3760,(R u83 (R u71 Z1155 71) 83)⟩,⟨(R Z1610 u64 64),Z2725,Z3920,(R Z1610 u64 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1698,Z2791,(R Z3969 u117 117)⟩,⟨Z469,Z1952,Z3158,Z4106⟩,⟨Z884,(R (R Z2195 u11 11) u44 44),Z3512,Z884⟩,⟨(R Z1295 u58 58),(R u57 (R u51 Z2502 51) 57),Z3823,(R Z1295 u58 58)⟩⟩,⟨⟨(R u70 Z273 70),Z1743,(R u127 Z2841 127),Z3998⟩,⟨(R (R Z606 u5 5) u29 29),(R u48 Z2019 48),(R u127 Z3291 127),(R Z4148 u117 117)⟩,⟨(R Z1003 u92 92),(R Z2271 u112 112),Z3632,(R Z1003 u92 92)⟩,⟨Z1395,(R Z2588 u122 122),Z3862,Z1395⟩⟩,⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z1803,Z2909,Z4028⟩,⟨(R u71 Z727 71),(R u57 Z2078 57),Z3328,(R u71 Z727 71)⟩,⟨(R u70 Z1100 70),(R Z2327 u125 125),Z3712,(R u70 Z1100 70)⟩,⟨(R u93 Z1510 93),Z2691,Z3902,(R u93 Z1510 93)⟩⟩,⟨⟨Z421,Z1883,(R u57 (R u51 Z3013 51) 57),Z4053⟩,⟨(R u83 (R u65 Z834 65) 83),Z2144,Z3382,(R u83 (R u65 Z834 65) 83)⟩,⟨Z1178,(R u127 Z2422 127),Z3776,Z1178⟩,⟨(R Z1637 u95 95),Z2756,(R Z3929 u117 117),(R Z1637 u95 95)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1850364 ok1850364)
