import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2464817 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2039929) (lf 155653) (lf 155653)) (node (lf 56628003282983) (lf 138549740404776) (lf 56628003282983) (lf 56628003282983)) (lf 106115691372703) (lf 136903761928345)) (node (node (lf 1695879) (lf 3350935) (lf 1695879) (lf 1695879)) (node (lf 12684992677) (lf 119861129461846) (lf 12684992677) (lf 12684992677)) (lf 117111747322053) (lf 51683221176352)) (node (node (lf 118209782145171) (lf 1089553) (lf 118209782145171) (lf 118209782145171)) (lf 101716973625493) (lf 120410416439491) (lf 136904835899561)) (node (node (lf 14832345237) (lf 16643981319) (lf 14832345237) (lf 14832345237)) (lf 7084382990303170461848) (lf 6107586627) (lf 7449927759))) (node (node (node (lf 73733) (lf 1153058409375531192) (lf 73733) (lf 73733)) (node (lf 31338833174565) (lf 109963377180726) (lf 31338833174565) (lf 31338833174565)) (lf 292768064398032928) (lf 6241869909)) (node (node (lf 3422724115) (lf 3326223) (lf 3422724115) (lf 3422724115)) (node (lf 12819226795) (lf 136354743648356) (lf 12819226795) (lf 12819226795)) (lf 56630687883331) (lf 4280131071041755430980)) (node (node (lf 3246879176145877778440) (lf 14227767301) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 105015642742935) (lf 14027432133) (lf 62129722712165)) (node (node (lf 14966841503) (lf 13422362641) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 120960574849172) (lf 141303419363561))) (node (node (node (lf 40134926082057) (lf 563013732344234044) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402121) (lf 12483084346) (lf 128104447402121) (lf 128104447402121)) (lf 141300197630113) (lf 139103053766813)) (node (node (lf 83418980732527781374738436) (lf 3211569) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132504104607919) (lf 57729796874311) (lf 61029942616103)) (node (node (lf 6789122479188201341064) (lf 16912449541) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136281) (lf 14027448519) (lf 139104396091627)) (node (node (lf 3422871587) (lf 16643981329) (lf 3422871587) (lf 3422871587)) (lf 103916399665309) (lf 999917878962077846) (lf 9445818463007429755056))) (node (node (node (lf 1417349) (lf 64878568783934) (lf 1417349) (lf 1417349)) (node (lf 837765199746654370) (lf 117661166649416) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734143692867) (lf 6376087639)) (node (node (lf 47830433718291) (lf 3342667) (lf 47830433718291) (lf 47830433718291)) (lf 3691405331) (lf 128107668906181) (lf 57731273269289)) (node (node (lf 981871590655615122) (lf 13422362631) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719529) (lf 101553901283135817486237712) (lf 9298240007368016167084)) (node (node (lf 99517413499043) (lf 131951596797976) (lf 99517413499043) (lf 99517413499043)) (lf 4362592315) (lf 66526426865737) (lf 8389566565)))) (node (node (node (node (lf 9518817198302440767492) (lf 545000433883217976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540203047) (lf 109963242962996) (lf 56628540203047) (lf 56628540203047)) (lf 864796144299327646) (lf 1117012018828214424)) (node (node (lf 927837191354318982) (lf 3326217) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719399) (lf 131955757547606) (lf 3288719399) (lf 3288719399)) (lf 7822338331541218279556) (lf 7181475939)) (node (node (lf 7896026205551422750854) (lf 11274616837) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101167217803412) (lf 1053955576194228418) (lf 132506789159081)) (node (node (lf 4228112407) (lf 10200743953) (lf 4228112407) (lf 4228112407)) (lf 34638710399003) (lf 4280059004650550607940) (lf 131957436268750))) (node (node (node (lf 1122437) (lf 2072763) (lf 1122437) (lf 1122437)) (node (lf 31338833158153) (lf 125356540198966) (lf 31338833158153) (lf 31338833158153)) (lf 106115691421857) (lf 68725718605853)) (node (node (lf 10134659219) (lf 3227927) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 16643981414) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 113812943986883) (lf 4280131071041755185188)) (node (node (lf 101715094462613) (lf 14630469637) (lf 101715094462613) (lf 101715094462613)) (lf 855785096552431766) (lf 15906480325) (lf 59930565189677)) (node (node (lf 2214830105) (lf 14362001425) (lf 2214830105) (lf 2214830105)) (lf 35738221977629) (lf 52232641470535) (lf 132507057856689))) (node (node (node (lf 6198790635083801870468) (lf 16980484317) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160357) (lf 138550948364346) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595480224) (lf 995415378645057692)) (node (node (lf 99516339626131) (lf 3277113) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607913) (lf 3246987285079943315464) (lf 4353927054535982366758)) (node (node (lf 7969822190145161576584) (lf 10200743943) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339638497305) (lf 14966972619) (lf 130307900350669)) (node (node (lf 93469629776035) (lf 92369177608216) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472885) (lf 48934106603593) (lf 958515))) (node (node (node (lf 1679533) (lf 141304224686273) (lf 1679533) (lf 1679533)) (node (lf 1053944579064422562) (lf 128656283091016) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 46734412161093) (lf 6376054815)) (node (node (lf 47832446984211) (lf 3309923) (lf 47832446984211) (lf 47832446984211)) (lf 1482805) (lf 8560226109437932765320) (lf 66527500738633)) (node (node (lf 4093911069) (lf 14362001415) (lf 4093911069) (lf 4093911069)) (lf 136901614297257) (lf 132505178579145) (lf 62129856929895)) (node (node (lf 125905692598437) (lf 100066832859176) (lf 125905692598437) (lf 125905692598437)) (lf 4362592303) (lf 5973286937) (lf 7852564533)))) (node (node (node (node (lf 1204359) (lf 141303956185305) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 125356405981236) (lf 100617059377319) (lf 100617059377319)) (lf 1581121) (lf 414381199000682522)) (node (node (lf 401425) (lf 3260685) (lf 401425) (lf 401425)) (node (lf 4228243495) (lf 14630568026) (lf 4228243495) (lf 4228243495)) (lf 8412670172896167501956) (lf 6913024067)) (node (node (lf 31338296188951) (lf 12214255621) (lf 31338296188951) (lf 31338296188951)) (lf 34638441930791) (lf 7315529805) (lf 1080992018976014504)) (node (node (lf 10805829783) (lf 12080021521) (lf 10805829783) (lf 10805829783)) (lf 12685107371) (lf 4280059004650550493204) (lf 62129856913489))) (node (node (node (lf 73735) (lf 138554170359994) (lf 73735) (lf 73735)) (node (lf 3837174995301750325284) (lf 136351656640566) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 141300197744825) (lf 8389369933)) (node (node (lf 1220629) (lf 3277083) (lf 1220629) (lf 1220629)) (node (lf 62125695672361) (lf 138554169589866) (lf 62125695672361) (lf 62125695672361)) (lf 927851487757353094) (lf 130307497435301)) (node (node (lf 119307280507017) (lf 835589) (lf 119307280507017) (lf 119307280507017)) (lf 31339772813353) (lf 5436465223) (lf 62129722662989)) (node (node (lf 88521357631641) (lf 15301640209) (lf 88521357631641) (lf 88521357631641)) (lf 68723570810925) (lf 4353854988144777674774) (lf 141303419314385))) (node (node (node (lf 368657) (lf 141304224653501) (lf 368657) (lf 368657)) (node (lf 8560118009301034123428) (lf 119859653066816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4765294659) (lf 1826911)) (node (node (lf 117108525703317) (lf 3195205) (lf 117108525703317) (lf 117108525703317)) (lf 8855301943827497287824) (lf 119310502125765) (lf 66527500755045)) (node (node (lf 10404368998033204142098) (lf 12080021511) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524816023593) (lf 16040845519) (lf 139104396091621)) (node (node (lf 55528894275619) (lf 105563317338136) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971869) (lf 8120901719) (lf 811091))) (node (node (node (lf 647185) (lf 141304157569216) (lf 647185) (lf 647185)) (node (lf 4094009381) (lf 117661971955796) (lf 4094009381) (lf 4094009381)) (lf 97926681079912863791333380) (lf 122610177982622)) (node (node (lf 84023517546408279781031942) (lf 3252619) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 33538930286613) (lf 1663051) (lf 66528037642281)) (node (node (lf 10805813403) (lf 15301640199) (lf 10805813403) (lf 10805813403)) (lf 136902151184565) (lf 1080978823225868432) (lf 62129856897103)) (node (node (lf 8412490009117514285188) (lf 116559507521576) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4228341791) (lf 136903762043093) (lf 8121147479)))) (node (node (node (node (lf 1597587) (lf 140754200363224) (lf 1597587) (lf 1597587)) (node (lf 819750800968704134) (lf 136351522422836) (lf 819750800968704134) (lf 819750800968704134)) (lf 35738221944865) (lf 14967070923)) (node (node (lf 1450129) (lf 3211535) (lf 1450129) (lf 1450129)) (node (lf 11879702695) (lf 138553095848026) (lf 11879702695) (lf 11879702695)) (lf 56629748359235) (lf 1876069)) (node (node (lf 31338296188949) (lf 12885426181) (lf 31338296188949) (lf 31338296188949)) (lf 4353710855362368028694) (lf 14027432139) (lf 59930565173291)) (node (node (lf 12819095707) (lf 12482723857) (lf 12819095707) (lf 12819095707)) (lf 35738222026781) (lf 121510330671253) (lf 508967238012370992))) (node (node (node (lf 1122439) (lf 68726792364093) (lf 1122439) (lf 1122439)) (node (lf 97318121824421) (lf 116560715481146) (lf 97318121824421) (lf 97318121824421)) (lf 141300197728441) (lf 121510733455565)) (node (node (lf 29139004497941) (lf 3227943) (lf 29139004497941) (lf 29139004497941)) (lf 91882494649641645491191824) (lf 1646665) (lf 129757741613220)) (node (node (lf 119307817394325) (lf 16107044869) (lf 119307817394325) (lf 119307817394325)) (lf 35737953558553) (lf 6375989319) (lf 68726792429645)) (node (node (lf 725166411895472272) (lf 15704342545) (lf 725166411895472272) (lf 725166411895472272)) (lf 106115557187757) (lf 122609976533143) (lf 9445818464107210014896))) (node (node (node (lf 1286289) (lf 7919747166) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034107016) (lf 131954281152576) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624729795) (lf 778327)) (node (node (lf 7822122132367603810436) (lf 3211591) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187619) (lf 119310502125705) (lf 62129454243913)) (node (node (lf 120407060603027) (lf 12482723847) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719541) (lf 7583965263) (lf 139104396091565)) (node (node (lf 55528894341157) (lf 119856968712216) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401632412) (lf 66526426882073) (lf 8389599349))) (node (node (node (lf 1433745) (lf 3195139) (lf 1433745) (lf 1433745)) (node (lf 12684992683) (lf 128657088397396) (lf 12684992683) (lf 12684992683)) (lf 125907571876035) (lf 6376103969)) (node (node (lf 118208171548823) (lf 1105925) (lf 118208171548823) (lf 118208171548823)) (lf 4279896855820162596884) (lf 113813212455107) (lf 136905372803301)) (node (node (lf 10805813397) (lf 15704342535) (lf 10805813397) (lf 10805813397)) (lf 106115288604825) (lf 5704933395) (lf 7449960551)) (node (node (lf 1368103) (lf 11275124776) (lf 1368103) (lf 1368103)) (lf 106115691405495) (lf 136903762043033) (lf 974903))))) (node (node (node (node (node (lf 155655) (lf 66527500640313) (lf 155655) (lf 155655)) (node (lf 56628540153895) (lf 100067638165556) (lf 56628540153895) (lf 56628540153895)) (lf 105015911309487) (lf 977398781112287384)) (node (node (lf 1433759) (lf 3178761) (lf 1433759) (lf 1433759)) (node (lf 15906218149) (lf 125358687682646) (lf 15906218149) (lf 15906218149)) (lf 125907840344261) (lf 51682952740896)) (node (node (lf 118209782210711) (lf 1187973) (lf 118209782210711) (lf 118209782210711)) (lf 103915996881045) (lf 129206509461699) (lf 128108474212521)) (node (node (lf 14832607389) (lf 16644104312) (lf 14832607389) (lf 14832607389)) (lf 9150449853405433495704) (lf 6107586579) (lf 7449927727))) (node (node (node (lf 172037) (lf 1153058409375531192) (lf 172037) (lf 172037)) (node (lf 26940786663433) (lf 116560447045686) (lf 26940786663433) (lf 26940786663433)) (lf 292766964886405152) (lf 8389369947)) (node (node (lf 5570207763) (lf 3195157) (lf 5570207763) (lf 5570207763)) (node (lf 12819226791) (lf 138553766936676) (lf 12819226791) (lf 12819226791)) (lf 56630687948871) (lf 4280131071041755430948)) (node (node (lf 3246879176145877762056) (lf 14228168788) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 104465954168998) (lf 14832771277) (lf 68727060930667)) (node (node (lf 1318945) (lf 13422960712) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 990910679573102740) (lf 132507192074417))) (node (node (node (lf 79791760533807327459983364) (lf 17249050861) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716705222821) (lf 128655343566906) (lf 101716705222821) (lf 101716705222821)) (lf 7121298999747529801888) (lf 139103053717709)) (node (node (lf 86321931657363) (lf 3309873) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766697) (lf 57729796874309) (lf 4353927054535982596166)) (node (node (lf 7969714099905612644488) (lf 16912523388) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953542185) (lf 14966989007) (lf 132507057873101)) (node (node (lf 11208532131) (lf 16644186232) (lf 11208532131) (lf 11208532131)) (lf 139100906021045) (lf 122060220711062) (lf 974965))) (node (node (node (lf 1679493) (lf 64878568783934) (lf 1679493) (lf 1679493)) (node (lf 1053937981860438178) (lf 119860189937736) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530236715075) (lf 6376087631)) (node (node (lf 30238650343447) (lf 3178833) (lf 30238650343447) (lf 30238650343447)) (lf 3959840803) (lf 128106595131529) (lf 66528037642341)) (node (node (lf 1286173) (lf 13422878792) (lf 1286173) (lf 1286173)) (lf 106115288719513) (lf 114912858317001) (lf 9298240007368015970476)) (node (node (lf 125905692565667) (lf 136349643374616) (lf 125905692565667) (lf 125905692565667)) (lf 35738356211759) (lf 48933972287513) (lf 8389566549)))) (node (node (node (node (lf 1204357) (lf 4464643554372395663416) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 116560312827956) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 864796144299262110) (lf 1794139)) (node (node (lf 1187857) (lf 3178765) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 136353804124246) (lf 4228259887) (lf 4228259887)) (lf 8412634141899923931268) (lf 6778806339)) (node (node (lf 1253401) (lf 11275378728) (lf 1253401) (lf 1253401)) (lf 103366241058964) (lf 1053962173398221003) (lf 136904835670185)) (node (node (lf 6375596055) (lf 10201735192) (lf 6375596055) (lf 6375596055)) (lf 279256166205636650) (lf 3394597273064513765396) (lf 131957436268718))) (node (node (node (lf 1220741) (lf 1925339) (lf 1220741) (lf 1220741)) (node (lf 57728185999397) (lf 12214648886) (lf 57728185999397) (lf 57728185999397)) (lf 141300197744829) (lf 6241820749)) (node (node (lf 10403094675) (lf 3277079) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 16912449638) (lf 1450033) (lf 1450033)) (lf 118210990497987) (lf 130307766132933)) (node (node (lf 119307280507029) (lf 14630821978) (lf 119307280507029) (lf 119307280507029)) (lf 104465886920854) (lf 15906611405) (lf 68726792478797)) (node (node (lf 4362346525) (lf 14362484822) (lf 4362346525) (lf 4362346525)) (lf 68723839311925) (lf 4353854988144777773126) (lf 141303419347153))) (node (node (node (lf 7379382255801213173892) (lf 16980484285) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447385737) (lf 109964048269376) (lf 128104447385737) (lf 128104447385737)) (lf 9445602264933327044768) (lf 1135028616763703452)) (node (node (lf 117108525670547) (lf 3277117) (lf 117108525670547) (lf 117108525670547)) (lf 7084346957107568115856) (lf 3837319124235667931144) (lf 4353927053985891008550)) (node (node (lf 7969822190145161560200) (lf 10201653272) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279119913) (lf 16040714443) (lf 130307900350637)) (node (node (lf 1351717) (lf 98966247473176) (lf 1351717) (lf 1351717)) (lf 139101174472877) (lf 66526426882133) (lf 974947))) (node (node (node (lf 918828892453732484) (lf 141303956250817) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1417261) (lf 131954818023496) (lf 1417261) (lf 1417261)) (lf 55530505183301) (lf 122610245099727)) (node (node (lf 47832447049751) (lf 3260777) (lf 47832447049751) (lf 47832447049751)) (lf 33538930286643) (lf 8560262138234951729288) (lf 66527500738601)) (node (node (lf 6241394717) (lf 14362402902) (lf 6241394717) (lf 6241394717)) (lf 136901614297241) (lf 941365585509941392) (lf 7584211051)) (node (node (lf 125906229469349) (lf 102265856147496) (lf 125906229469349) (lf 125906229469349)) (lf 4362592287) (lf 8120901657) (lf 7852433461)))) (node (node (node (node (lf 1335431) (lf 141303956185273) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 12080431156) (lf 100617059360931) (lf 100617059360931)) (lf 35738356260921) (lf 14967087323)) (node (node (lf 663569) (lf 3293453) (lf 663569) (lf 663569)) (node (lf 7449468967) (lf 128657491050586) (lf 7449468967) (lf 7449468967)) (lf 1630279) (lf 6913024035)) (node (node (lf 48930482233367) (lf 12214902838) (lf 48930482233367) (lf 48930482233367)) (lf 4353710855362368127014) (lf 6241755205) (lf 1117020815994978472)) (node (node (lf 12819112095) (lf 12080783412) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 121510599237829) (lf 508967238281003088))) (node (node (node (lf 188423) (lf 2072701) (lf 188423) (lf 188423)) (node (lf 3837174991453258285064) (lf 138550679928886) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 141300197744817) (lf 8389369885)) (node (node (lf 29138736029715) (lf 3178785) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446953) (lf 136355548954736) (lf 62126769446953) (lf 62126769446953)) (lf 963880284776317062) (lf 129757943210180)) (node (node (lf 119309428007063) (lf 1089638) (lf 119309428007063) (lf 119309428007063)) (lf 31339772813337) (lf 6376005711) (lf 62129722662957)) (node (node (lf 106113677910173) (lf 15302008932) (lf 106113677910173) (lf 106113677910173)) (lf 68723570810909) (lf 4353854987594686316566) (lf 141303419314353))) (node (node (node (lf 630801) (lf 141304224522429) (lf 630801) (lf 630801)) (node (lf 8560081976655523119240) (lf 125357211287616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570601027) (lf 6376087639)) (node (node (lf 117110136316053) (lf 3227973) (lf 117110136316053) (lf 117110136316053)) (lf 8855301943827363070096) (lf 128106595147973) (lf 57731273498697)) (node (node (lf 87421711769747) (lf 12080701492) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023577) (lf 8781650092566125297862) (lf 132507057823949)) (node (node (lf 29140078370853) (lf 109961363914776) (lf 29140078370853) (lf 29140078370853)) (lf 7084401006900703232156) (lf 5973401625) (lf 811059))) (node (node (node (lf 647199) (lf 141303889133760) (lf 647199) (lf 647199)) (node (lf 7315365933) (lf 119860995244116) (lf 7315365933) (lf 7315365933)) (lf 97926681115943859833552900) (lf 122610177917086)) (node (node (lf 100615582834835) (lf 3187075) (lf 100615582834835) (lf 100615582834835)) (lf 2213861519564692815892) (lf 58829979623499) (lf 62129453998121)) (node (node (lf 10537361557) (lf 15301927012) (lf 10537361557) (lf 10537361557)) (lf 101716973658265) (lf 5839167571) (lf 62129856897071)) (node (node (lf 8412526037914533249156) (lf 117659019165736) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4228309039) (lf 119311441764505) (lf 8121147447)))) (node (node (node (node (lf 1597603) (lf 140754200363192) (lf 1597603) (lf 1597603)) (node (lf 819750800901554310) (lf 138550545711156) (lf 819750800901554310) (lf 819750800901554310)) (lf 2398355985748246003744) (lf 14967070875)) (node (node (lf 1712273) (lf 3244303) (lf 1712273) (lf 1712273)) (node (lf 12819243183) (lf 15301656676) (lf 12819243183) (lf 12819243183)) (lf 47834058006599) (lf 59930430971973)) (node (node (lf 3246771085906328846344) (lf 12885991488) (lf 3246771085906328846344) (lf 3246771085906328846344)) (lf 105015777091751) (lf 13758980293) (lf 15906726091)) (node (node (lf 14966579355) (lf 12483436602) (lf 14966579355) (lf 14966579355)) (lf 68723839311931) (lf 120960776315076) (lf 508966138500743216))) (node (node (node (lf 1237127) (lf 68727262249052) (lf 1237127) (lf 1237127)) (node (lf 128104447402149) (lf 117660227125306) (lf 128104447402149) (lf 128104447402149)) (lf 106115557105825) (lf 139103053766869)) (node (node (lf 46731190542357) (lf 3162411) (lf 46731190542357) (lf 46731190542357)) (lf 91882494649641645356941328) (lf 44535120453701) (lf 1062977070777794724)) (node (node (lf 101715094446217) (lf 16107217008) (lf 101715094446217) (lf 101715094446217)) (lf 66524816023607) (lf 7449731143) (lf 68726792429613)) (node (node (lf 864779649745649808) (lf 15704662122) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115557187741) (lf 122060287959238) (lf 8892402629997261095088))) (node (node (node (lf 1417361) (lf 7919747134) (lf 1417361) (lf 1417361)) (node (lf 10994736874783114616866) (lf 136352327729216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 111063963566275) (lf 6376054815)) (node (node (lf 7822230220957683957892) (lf 3342663) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557187603) (lf 128106595147913) (lf 62129454243881)) (node (node (lf 120407194820755) (lf 12483354682) (lf 120407194820755) (lf 120407194820755)) (lf 101717107974313) (lf 5436448841) (lf 139104127590605)) (node (node (lf 95119098552483) (lf 125354526933016) (lf 95119098552483) (lf 95119098552483)) (lf 9298010295745849426076) (lf 5973385289) (lf 8121131109))) (node (node (node (lf 1695889) (lf 3219847) (lf 1695889) (lf 1695889)) (node (lf 15906218155) (lf 131955623329876) (lf 15906218155) (lf 15906218155)) (lf 117111747289283) (lf 6376071249)) (node (node (lf 118209782161559) (lf 1089543) (lf 118209782161559) (lf 118209782161559)) (lf 4279914870218672078868) (lf 120410416455883) (lf 132506789388489)) (node (node (lf 12684894365) (lf 15704580202) (lf 12684894365) (lf 12684894365)) (lf 136902151184553) (lf 6107619411) (lf 61030076833839)) (node (node (lf 30239321546787) (lf 128654135607336) (lf 30239321546787) (lf 30239321546787)) (lf 106115691405487) (lf 136903762026697) (lf 7986798679))))) (node (node (node (node (node (lf 548883) (lf 545000433883349080) (lf 548883) (lf 548883)) (node (lf 56628003266595) (lf 102266661453876) (lf 56628003266595) (lf 56628003266595)) (lf 105015911309471) (lf 1117012018962530456)) (node (node (lf 1695903) (lf 3211529) (lf 1695903) (lf 1695903)) (node (lf 15906349229) (lf 14362132566) (lf 15906349229) (lf 15906349229)) (lf 125908377215173) (lf 50583441113120)) (node (node (lf 6715326495144419672198) (lf 10200743941) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103366442524836) (lf 129207314800843) (lf 136905372803273)) (node (node (lf 4228128799) (lf 16912449543) (lf 4228128799) (lf 4228128799)) (lf 9150449853405299277976) (lf 1744981) (lf 132507192090831))) (node (node (node (lf 303109) (lf 2072811) (lf 303109) (lf 303109)) (node (lf 57727649128487) (lf 117659958689846) (lf 57727649128487) (lf 57727649128487)) (lf 106115691421881) (lf 6241869853)) (node (node (lf 1812127763) (lf 3277077) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 15704342630) (lf 16040452263) (lf 16040452263)) (lf 98530627489893313900199942) (lf 3984965149814424109092)) (node (node (lf 88520954929301) (lf 14362001413) (lf 88520954929301) (lf 88520954929301)) (lf 104465954168982) (lf 15906513101) (lf 68726792478821)) (node (node (lf 2214846489) (lf 14227767313) (lf 2214846489) (lf 2214846489)) (lf 68723570860061) (lf 1761367) (lf 141303419347177))) (node (node (node (lf 79791760605864921497911300) (lf 17249050845) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121808009) (lf 131953878499386) (lf 97318121808009) (lf 97318121808009)) (lf 9445602264933595545776) (lf 139103053717661)) (node (node (lf 99516071190675) (lf 3162419) (lf 99516071190675) (lf 99516071190675)) (lf 132503030833321) (lf 57730333745221) (lf 4353927054535982596134)) (node (node (lf 7969822190145161576596) (lf 1187847) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953542169) (lf 16040730831) (lf 132507057873069)) (node (node (lf 11476967587) (lf 16912449553) (lf 11476967587) (lf 11476967587)) (lf 106115557138605) (lf 1777753) (lf 958563))) (node (node (node (lf 1417373) (lf 141304224751857) (lf 1417373) (lf 1417373)) (node (lf 1053944579064430763) (lf 125357748158536) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 46734412128323) (lf 6376087583)) (node (node (lf 47830836387863) (lf 3211601) (lf 47830836387863) (lf 47830836387863)) (lf 3959840787) (lf 8560262142083443769540) (lf 62129454227529)) (node (node (lf 2214830107) (lf 14227767303) (lf 2214830107) (lf 2214830107)) (lf 136902151184567) (lf 132505178595533) (lf 9298226494919463764140)) (node (node (lf 125906229436579) (lf 138548666662936) (lf 125906229436579) (lf 125906229436579)) (lf 35738356211743) (lf 66526426865689) (lf 8389566517)))) (node (node (node (node (lf 1335429) (lf 545000433077911608) (lf 1335429) (lf 1335429)) (node (lf 96218610196643) (lf 117659824472116) (lf 96218610196643) (lf 96218610196643)) (lf 864796144030826654) (lf 423388948615282762)) (node (node (lf 139273) (lf 3195149) (lf 139273) (lf 139273)) (node (lf 7449485359) (lf 138552827412566) (lf 7449485359) (lf 7449485359)) (lf 8412670170696942895236) (lf 6778806307)) (node (node (lf 18143619768341) (lf 12080021509) (lf 18143619768341) (lf 18143619768341)) (lf 846777897163456660) (lf 5436448837) (lf 1117024664621449416)) (node (node (lf 6375858207) (lf 11274616849) (lf 6375858207) (lf 6375858207)) (lf 279256166205636634) (lf 4280059004650550607892) (lf 131407344681134))) (node (node (node (lf 1351813) (lf 1925307) (lf 1351813) (lf 1351813)) (node (lf 57727112224777) (lf 128655075131446) (lf 57727112224777) (lf 57727112224777)) (lf 106115691389105) (lf 8389369941)) (node (node (lf 10403111059) (lf 3162395) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688745) (lf 131957099724906) (lf 62125695688745) (lf 62125695688745)) (lf 118211393167559) (lf 130307766132901)) (node (node (lf 88520954929289) (lf 15301640197) (lf 88520954929289) (lf 88520954929289)) (lf 1515577) (lf 8707854109071898132676) (lf 68726792478765)) (node (node (lf 4362346521) (lf 14630469649) (lf 4362346521) (lf 4362346521)) (lf 68723839311917) (lf 4353854988144777773078) (lf 141303419347121))) (node (node (node (lf 7379454313395251101828) (lf 16980353213) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521225897) (lf 116561118134336) (lf 128105521225897) (lf 128105521225897)) (lf 9445602263833815416992) (lf 1135028616763637916)) (node (node (lf 117110136283283) (lf 3277119) (lf 117110136283283) (lf 117110136283283)) (lf 8855234388183685070992) (lf 3837319128084159971336) (lf 1908841)) (node (node (lf 50031738724379) (lf 11274616839) (lf 50031738724379) (lf 50031738724379)) (lf 66524279119897) (lf 14966972615) (lf 139104127639757)) (node (node (lf 29139809902627) (lf 100065759117336) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472861) (lf 48934106603545) (lf 974931))) (node (node (node (lf 253969) (lf 141304157634800) (lf 253969) (lf 253969)) (node (lf 3288703013) (lf 136352864600136) (lf 3288703013) (lf 3288703013)) (lf 55531042054213) (lf 122610245099679)) (node (node (lf 84022336846697872777953286) (lf 3342701) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 31339638579221) (lf 8560262142083443769480) (lf 57731139051561)) (node (node (lf 4093878293) (lf 14630469639) (lf 4093878293) (lf 4093878293)) (lf 106115288703145) (lf 1080978823360118928) (lf 62129856929839)) (node (node (lf 125906229502117) (lf 105564391079976) (lf 125906229502117) (lf 125906229502117)) (lf 4228341815) (lf 66526426767385) (lf 991351)))) (node (node (node (node (lf 1597575) (lf 141303956054201) (lf 1597575) (lf 1597575)) (node (lf 783718705347707014) (lf 128654940913716) (lf 783718705347707014) (lf 783718705347707014)) (lf 35738356260913) (lf 14832853195)) (node (node (lf 1187977) (lf 3326221) (lf 1187977) (lf 1187977)) (node (lf 7449600047) (lf 131956025983066) (lf 7449600047) (lf 7449600047)) (lf 43435608825923) (lf 7181459523)) (node (node (lf 31337759301641) (lf 12482723845) (lf 31337759301641) (lf 31337759301641)) (lf 4353710855362368126998) (lf 7315497029) (lf 1117024664621220008)) (node (node (lf 14966595743) (lf 12214255633) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 121510599237781) (lf 508967238281003056))) (node (node (node (lf 319495) (lf 68727329366109) (lf 319495) (lf 319495)) (node (lf 3837174995301750325256) (lf 105565599039546) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 141300197744801) (lf 68725718556749)) (node (node (lf 46730922074131) (lf 3211553) (lf 46730922074131) (lf 46730922074131)) (node (lf 91880723694654925561987088) (lf 138554572243056) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 963883583378350214) (lf 129757943210148)) (node (node (lf 88520954912905) (lf 15704342533) (lf 88520954912905) (lf 88520954912905)) (lf 66524279136309) (lf 7449747535) (lf 68727060930637)) (node (node (lf 106113677910169) (lf 835601) (lf 106113677910169) (lf 106113677910169)) (lf 95507501207548606221221916) (lf 122610110881943) (lf 132506789224625))) (node (node (node (lf 630813) (lf 1153060608667254972) (lf 630813) (lf 630813)) (node (lf 8560118005452542083208) (lf 12885737536) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13356277955) (lf 778331)) (node (node (lf 117110136348821) (lf 3342661) (lf 117110136348821) (lf 117110136348821)) (lf 3691421747) (lf 119311039013063) (lf 57731273498665)) (node (node (lf 120407194837147) (lf 12214255623) (lf 120407194837147) (lf 120407194837147)) (lf 66524279021593) (lf 1712209) (lf 132507057823917)) (node (node (lf 55528357437477) (lf 116558433779736) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697964) (lf 66526426882121) (lf 679987))) (node (node (node (lf 9961593105864873607174) (lf 3162371) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686315) (lf 125358553464916) (lf 11879686315) (lf 11879686315)) (lf 112713432342723) (lf 122609909481630)) (node (node (lf 118207768879251) (lf 3219847) (lf 118207768879251) (lf 118207768879251)) (lf 4279914871868140961828) (lf 58829979607107) (lf 66527500509225)) (node (node (lf 12684861595) (lf 835591) (lf 12684861595) (lf 12684861595)) (lf 136901614280873) (lf 6107603027) (lf 7584211023)) (node (node (lf 8412526040113556504708) (lf 119858042454056) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228309023) (lf 136903762043081) (lf 974951)))) (node (node (node (node (lf 873787397950718084) (lf 140754200232120) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 102266795671606) (lf 1384489) (lf 1384489)) (lf 292768064666533936) (lf 999920078253801626)) (node (node (lf 1543675923) (lf 3260687) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 128658162139236) (lf 16040468655) (lf 16040468655)) (lf 56630151028807) (lf 57731139018789)) (node (node (lf 3246879176145877778452) (lf 13422362629) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 105015777091735) (lf 14832738507) (lf 1071986469458493610)) (node (node (lf 12819095703) (lf 12885426193) (lf 12819095703) (lf 12819095703)) (lf 33539064504365) (lf 120960776315028) (lf 132507192107241))) (node (node (node (lf 1368199) (lf 68727262249020) (lf 1368199) (lf 1368199)) (node (lf 128104984289447) (lf 119859250413626) (lf 128104984289447) (lf 128104984289447)) (lf 141300197728433) (lf 121510733455517)) (node (node (lf 46732801155093) (lf 3195179) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783081) (lf 48933166964805) (lf 61029942616163)) (node (node (lf 119307280490633) (lf 16643981317) (lf 119307280490633) (lf 119307280490633)) (lf 31339772715033) (lf 7449862223) (lf 110016824881924623227781164)) (node (node (lf 864779649745617040) (lf 16107044881) (lf 864779649745617040) (lf 864779649745617040)) (lf 139101174472891) (lf 122060287959190) (lf 9445818464107209818288))) (node (node (node (lf 1679505) (lf 7919616062) (lf 1679505) (lf 1679505)) (node (lf 96218878664867) (lf 138551351017536) (lf 96218878664867) (lf 96218878664867)) (lf 1613893) (lf 778319)) (node (node (lf 1237015) (lf 3162443) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 119311039013061) (lf 66527500755017)) (node (node (lf 120409073868947) (lf 12885426183) (lf 120409073868947) (lf 120409073868947)) (lf 101717107974297) (lf 7583965261) (lf 139104127590573)) (node (node (lf 99517145063587) (lf 10201382936) (lf 99517145063587) (lf 99517145063587)) (lf 1564735) (lf 8120901717) (lf 8121131093))) (node (node (node (lf 1302663) (lf 3227907) (lf 1302663) (lf 1302663)) (node (lf 11879686309) (lf 136353669906516) (lf 11879686309) (lf 11879686309)) (lf 125907840311491) (lf 51683221241936)) (node (node (lf 100615985488019) (lf 139269) (lf 100615985488019) (lf 100615985488019)) (lf 4279914871868140847124) (lf 120410282221763) (lf 132506789388457)) (node (node (lf 14832378013) (lf 16107044871) (lf 14832378013) (lf 14832378013)) (lf 136902151184537) (lf 5839151171) (lf 7449960527)) (node (node (lf 56627600613411) (lf 131952670539816) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405471) (lf 119311307448473) (lf 7986798647))))) (node (node (node (node (node (lf 548899) (lf 545000433883349048) (lf 548899) (lf 548899)) (node (lf 56628540137507) (lf 105565196386356) (lf 56628540137507) (lf 56628540137507)) (lf 864796144299327662) (lf 1117012018962432152)) (node (node (lf 1695919) (lf 3227913) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488486564) (lf 128657222615126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377247941) (lf 6913040483)) (node (node (lf 7895918115861830975622) (lf 10201636888) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103366442524820) (lf 129207314768067) (lf 136905372803241)) (node (node (lf 6375612447) (lf 16912539772) (lf 6375612447) (lf 6375612447)) (lf 1531963) (lf 46734814781461) (lf 132507192090799))) (node (node (node (lf 565253) (lf 2072795) (lf 565253) (lf 565253)) (node (lf 26940786647049) (lf 119858981978166) (lf 26940786647049) (lf 26940786647049)) (lf 106115691421873) (lf 68725718605909)) (node (node (lf 5570224147) (lf 3211543) (lf 5570224147) (lf 5570224147)) (node (lf 16040583343) (lf 16107044966) (lf 16040583343) (lf 16040583343)) (lf 98531217785703672605851654) (lf 4280113054993776934948)) (node (node (lf 84122774184073) (lf 14362386518) (lf 84122774184073) (lf 84122774184073)) (lf 101167352037526) (lf 14832738501) (lf 59930565189709)) (node (node (lf 35736342732825) (lf 14228267092) (lf 35736342732825) (lf 35736342732825)) (lf 35738221977645) (lf 52232775721031) (lf 132507057856721))) (node (node (node (lf 110512261243017) (lf 17249050813) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289445) (lf 136351925076026) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933595545760) (lf 1135028616763703500)) (node (node (lf 117108257235091) (lf 3211577) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607917) (lf 3837319128084159971396) (lf 4353900032388126785574)) (node (node (lf 7969822186296669536392) (lf 1187975) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023605) (lf 13893198023) (lf 139104127639781)) (node (node (lf 11476983971) (lf 16912621692) (lf 11476983971) (lf 11476983971)) (lf 106115557138589) (lf 5973401685) (lf 958547))) (node (node (node (lf 1679517) (lf 141304224751809) (lf 1679517) (lf 1679517)) (node (lf 1053944578930204834) (lf 13422608456) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55531042021443) (lf 6376054863)) (node (node (lf 47832447000599) (lf 3318163) (lf 47832447000599) (lf 47832447000599)) (lf 92484965266054652776169490) (lf 7969930299079227113608) (lf 62129454227497)) (node (node (lf 2214830101) (lf 14228185172) (lf 2214830101) (lf 2214830101)) (lf 101717107875993) (lf 132505178595529) (lf 1957999)) (node (node (lf 99517413531813) (lf 98967321215016) (lf 99517413531813) (lf 99517413531813)) (lf 4362592311) (lf 8120901705) (lf 7852564565)))) (node (node (node (node (lf 1597573) (lf 544999333566283832) (lf 1597573) (lf 1597573)) (node (lf 100616656707747) (lf 119858847760436) (lf 100616656707747) (lf 100616656707747)) (lf 860289795624386718) (lf 423388948615282714)) (node (node (lf 270353) (lf 3244301) (lf 270353) (lf 270353)) (node (lf 7449468971) (lf 125358956118106) (lf 7449468971) (lf 7449468971)) (lf 8412670172895966150788) (lf 7181492323)) (node (node (lf 18143619768329) (lf 12080685108) (lf 18143619768329) (lf 18143619768329)) (lf 1499191) (lf 6241787981) (lf 1117024664621449384)) (node (node (lf 10805829787) (lf 11275477032) (lf 10805829787) (lf 10805829787)) (lf 270248416591036442) (lf 4280040988602572242964) (lf 1974385))) (node (node (node (lf 1613957) (lf 1794235) (lf 1613957) (lf 1613957)) (node (lf 2066251531580122365960) (lf 131953610063926) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115691389089) (lf 6241820701)) (node (node (lf 84672462880915) (lf 3195163) (lf 84672462880915) (lf 84672462880915)) (node (lf 62126769446959) (lf 136355146301546) (lf 62126769446959) (lf 62126769446959)) (lf 118211393151171) (lf 128108474179749)) (node (node (lf 119307817394327) (lf 15301910628) (lf 119307817394327) (lf 119307817394327)) (lf 35737953558581) (lf 1695823) (lf 68727060930661)) (node (node (lf 87045020344130017658339344) (lf 14630920282) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723839311901) (lf 4353827965996922093590) (lf 132507057660081))) (node (node (node (lf 237585) (lf 141304224653533) (lf 237585) (lf 237585)) (node (lf 6789194545579406164104) (lf 117660629778496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1597507) (lf 1135028616360984732)) (node (node (lf 99516339658901) (lf 3350935) (lf 99516339658901) (lf 99516339658901)) (lf 8855301943827497320592) (lf 3837319128084159954952) (lf 62129454243941)) (node (node (lf 10404224882845128286226) (lf 11275395112) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953443865) (lf 16040714439) (lf 139104127639725)) (node (node (lf 55528088969251) (lf 102264782405656) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971885) (lf 5973401673) (lf 974899))) (node (node (node (lf 385041) (lf 141304157634752) (lf 385041) (lf 385041)) (node (lf 7315267629) (lf 138551887888456) (lf 7315267629) (lf 7315267629)) (lf 55531042086981) (lf 122610177982670)) (node (node (lf 84023517438318590189256710) (lf 3285391) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 33538661834789) (lf 8560262142083443753096) (lf 66528037642313)) (node (node (lf 6241361941) (lf 14630838362) (lf 6241361941) (lf 6241361941)) (lf 106115288703129) (lf 1080978823360086160) (lf 7584211047)) (node (node (lf 6641602578041397330052) (lf 109962437656616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228341807) (lf 119311441764553) (lf 8121147495)))) (node (node (node (node (lf 1335443) (lf 136904835801273) (lf 1335443) (lf 1335443)) (node (lf 819747502366670982) (lf 131953475846196) (lf 819747502366670982) (lf 819747502366670982)) (lf 35738356260897) (lf 14832853147)) (node (node (lf 1319057) (lf 3162383) (lf 1319057) (lf 1319057)) (node (lf 11879702699) (lf 136354072559706) (lf 11879702699) (lf 11879702699)) (lf 47833655337027) (lf 106993846205060452603936802)) (node (node (lf 48932092846103) (lf 12483338298) (lf 48932092846103) (lf 48932092846103)) (lf 4353683833214512447510) (lf 7315628109) (lf 1925227)) (node (node (lf 10671579287) (lf 12215001142) (lf 10671579287) (lf 10671579287)) (lf 35738222026805) (lf 119311307415701) (lf 508967238280806448))) (node (node (node (lf 581639) (lf 68727329366077) (lf 581639) (lf 581639)) (node (lf 3837174995301750308872) (lf 109963645616186) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115557171377) (lf 68725718556701)) (node (node (lf 46732801122323) (lf 3277089) (lf 46732801122323) (lf 46732801122323)) (node (lf 91882494582086001678942224) (lf 138555109113976) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 963883583311200390) (lf 127558718357668)) (node (node (lf 101715631349909) (lf 15704563818) (lf 101715631349909) (lf 101715631349909)) (lf 35737953558569) (lf 6375989323) (lf 68727060930605)) (node (node (lf 106113677893785) (lf 1187942) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187765) (lf 119311441649815) (lf 9445818464107210014928))) (node (node (node (lf 9887797121271134814212) (lf 7449862207) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123400) (lf 128655746220096) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624713411) (lf 6376054863)) (node (node (lf 6641530511650192507012) (lf 3162439) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959857203) (lf 128107668906183) (lf 66528037642343)) (node (node (lf 102814874558611) (lf 12214919222) (lf 102814874558611) (lf 102814874558611)) (lf 94300641436780481776779288) (lf 5436465225) (lf 139104396091597)) (node (node (lf 55528894308389) (lf 117657945423896) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401697948) (lf 48934106505241) (lf 531488534281470002))) (node (node (node (lf 1302673) (lf 3187075) (lf 1302673) (lf 1302673)) (node (lf 11611234469) (lf 14227914836) (lf 11611234469) (lf 11611234469)) (lf 117111478853827) (lf 6376104025)) (node (node (lf 100615985504407) (lf 57349) (lf 100615985504407) (lf 100615985504407)) (lf 4279914871868140961812) (lf 12175328513094859710530) (lf 108807751488355205353373736)) (node (node (lf 14832345243) (lf 1106022) (lf 14832345243) (lf 14832345243)) (lf 136901614280857) (lf 5704933443) (lf 7584210991)) (node (node (lf 8412526040113757855876) (lf 125355600674856) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 96111964126363120197550110) (lf 119311441666201) (lf 974935)))) (node (node (node (node (lf 1089541) (lf 136904768684216) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 105565330604086) (lf 26940786663461) (lf 26940786663461)) (lf 292768064666533920) (lf 1810525)) (node (node (lf 1812111379) (lf 3293455) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 131956697071716) (lf 11745452199) (lf 11745452199)) (lf 56630687899719) (lf 59930162274341)) (node (node (lf 3246879172297385738248) (lf 13422862408) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 101717107859607) (lf 15906480331) (lf 1941613)) (node (node (lf 14966579351) (lf 12886089792) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 118761551593620) (lf 141303419363565))) (node (node (node (lf 1630343) (lf 68727262117948) (lf 1630343) (lf 1630343)) (node (lf 128105521160359) (lf 125356808634426) (lf 128105521160359) (lf 128105521160359)) (lf 141300197728417) (lf 139103053766861)) (node (node (lf 46732801187861) (lf 3178801) (lf 46732801187861) (lf 46732801187861)) (lf 132503030849705) (lf 40136939708425) (lf 61029942616135)) (node (node (lf 119309428007061) (lf 16644087928) (lf 119309428007061) (lf 119309428007061)) (lf 66524279136297) (lf 14027448523) (lf 132507057873125)) (node (node (lf 2617548835) (lf 16107315312) (lf 2617548835) (lf 2617548835)) (lf 103916399665325) (lf 118761685827734) (lf 9445818464106941382832))) (node (node (node (lf 1286277) (lf 7382745150) (lf 1286277) (lf 1286277)) (node (lf 102815948431523) (lf 116561655005256) (lf 102815948431523) (lf 102815948431523)) (lf 42336097181763) (lf 778271)) (node (node (lf 30238247673875) (lf 3195211) (lf 30238247673875) (lf 30238247673875)) (lf 3691405347) (lf 128107132035269) (lf 66527500754985)) (node (node (lf 837756402579759250) (lf 12886007872) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614297269) (lf 7583965257) (lf 9298240007368016167116)) (node (node (lf 125905424130211) (lf 128653061865496) (lf 125905424130211) (lf 125905424130211)) (lf 35738356244535) (lf 5973385241) (lf 8121131061))) (node (node (node (lf 1433735) (lf 3252619) (lf 1433735) (lf 1433735)) (node (lf 12685025453) (lf 138552693194836) (lf 12685025453) (lf 12685025453)) (lf 125908377182403) (lf 51683221241888)) (node (node (lf 118208171532435) (lf 1187845) (lf 118208171532435) (lf 118208171532435)) (lf 103916265447573) (lf 129206375243971) (lf 136904835899593)) (node (node (lf 12684861589) (lf 16107233392) (lf 12684861589) (lf 12684861589)) (lf 136901614182553) (lf 5839151123) (lf 7449960495)) (node (node (lf 30239724216359) (lf 136350717116456) (lf 30239724216359) (lf 30239724216359)) (lf 106115691372719) (lf 136903762026649) (lf 7986667575))))))
set_option maxRecDepth 524288 in
private def p2464817 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1054073891101ba00045d68b8f12320d9408586a8883324445d184191686246220ccbcb121a0094010881d10320da43668909046e0094011841905e52ebe1ee8b9e975b24445d181ad1232219c1b2894117aa1fdc32c8915175e2eb44864baf804a2cb63f28b2c975b2dbc5bcc3dd10b91056492800101ba10545bc8bac96a324c45a8892c975b2eb4196881c96f32de42f889210bea2474498802700462ed449c8865175d2ed601380210abe1b642674b79977e24641968027004216fc40f84930d9a2ed4085870b12120cf41a4891116f224325dfc8ff11f20ce41a2834f122224344848b89165e08442df85bd0a9a06840444415924a000420a8bad8be2248401380230b1618b43108941104e24a220ac415174a24645a18911175a2f025dec45509612ed6265891c975f2ef44a04415924a000406e802700462e9448c886712822efc43584151271045e3fa811697570d7c40f4ba580022e3e0118021169706b409140018ba600045d24b478ea601aa47ec6df100d23de328887f8fda217208bc78110b1000649285c501ba000448c887f168624442e280dd022e21fc5d78bc090ff21ac2ef89391242105658f89310ca208be3fa80f18ede2162000cbb51222249408b80dd000223dc5a5818901e222a443f889b07ba2e2448688fd11ee0fa41f08075122a14bc5a3832503f20da4484802500460084117841505e52d2e0128023171e24345a58baa97770684151840a971f2cbc1af8b8f0fea24c25c7c5c5103e1b340fc802500422eec5c74bb5924a03741f38bb497d70eac20f4bb5976a2eaa5ddc5c516ae1c1c5dd4be98fb61f64496894103d62f9e1e4830496a3009c0128b5097cb12143594be38eae1f025bec8ff003e1b3436e86d70da22df448e8939125a0f141e384270ace01ac3a987c097871d5c5e14b6d8fe22db45b7842b12622f865be880497af0e8417d4b3797ae2cdc48c4bdf8ede2f7634386c297b7127c5ecc6870d8d2cde196810b0d5224341a4890917b2206a354cb2f17122f2c1ff881b0d9a2f6459b89308d4b1a943e286a8966f23e40138021003e085400b81c3060a0c241e380d90bf62cda5ecc6cd004e00843858b3712612f5e196802700420d3c484881b12621b343858b3697ab0fe41924bd3856608da5e8c78310b52df63688b7c979f0a8c0444bcd89261b0a5e5c35f10392f261cd841e8a6b14d442c4bc786e220725e2c65110b12ebe2f58baf12792eb640e837b17592f0e3ac806a97830094010881d10320dec3668b8e977f24845dec62d0b152eee49c893117731dbc42d4bb78e0a20625dac7fd12611b2e3bc86ca976712042cd4bb185ba0c4a5d7c5c510322ebc2f4891c915b23cc4564bad975a24c25d7c9310e162eb610189089757177c4908b1f1753194442e4ba78e162d5a5d2c5eb12792e8e0118021024516463f98b9a8b17162c3e38590915f23d44574ba18fbe20225cfc6590fee21725cec4f908b52e6e3ec880897331dd442c4b9787920d642234b958fe220225c9c3030d712e46330885c971f08cc4844b8d890e01aa5c5c5730b1d2e261af8324970f0e6c41f4b8588f6166a5c1c75d00d52e061bd881a96ff07141314b7d96aa24b25bdc5f1103d2de61b288f9003e2cbc5b782a3042a005c0e1830506120f1c21580d916ef17c440e4b7586e2206a5b9c65510b92dc632885bc96df0d641924b6d91fe007c3ed87dd0fbe1f644968921121a25041ad81eb060a0f3c1e8806b090e1d6c35c4b6b8cda170a5b4c2c908992d9e1bd8b658592095a5b1c3cb00d52d861ad832696bf219c40e4b5d892616fa5adc91d1272157c2674b59804a008c17c4b5786ea207a5aac1eb06092d4e311883e96a31a1c35348b991e222e25a7c867169b0d9440d42fd8fd60be2179c2f30f920bf25a5c7c316931f3c17c4b47865623fc47c8405080602225a2c86716870d9440e4b41890a13ba59fc5fb10312cf625185ab0a7a1b0a59dc371167321ac40d4b37923a127c2654b3586b22cc2599c5ef0b7d2cc61e4844c965f0d7c1934b2d85ae0e8417a4b2b85aa0cc417c4b298fce11b43534b278d0e1a8a592c4870b2e0c2c1e38b23878a01aa590c5750fad2c7e2f885bc963b1adc35a85290eaa01aa58dc6b70d6a14a42444b198fba201258bc7ed10b52bce3f28af2962b080c3624b138e421a82588c0eb01d2081c1048aef95de0022587c0b10b192c3607383149617080c1894b0981ce16b2583c6b90d661c040f74afb8012076457d463f8c7e01aa582c5f70b7d2c0e44c8b0180ae21ee43d888c95ff1da4362487590ea002257ec00915f7015c43a88f311151d3e2e288048e9b1d3c3a6806a95f31b5c4024af78ff20fb442d4af58e5e2bce1d5883c95e31fec3614aef80ea21e447a889895db226403a4aeb8676201a574c2dd0fad2b9e1b38148901f203c3e1880c95cb03ec2df4ae38dae1fbc4034ae18fb61b8c4034adf819a167a56ec7dd10112b6e0ee830895b3034c2cf4ad7890a2b560f586b695a7284c36b8a1695a30d1c50f4acf943e2b361a889e8959729dc36b8a7a959317442f38a60958f28842ea8a24958b2b0c50f834714052b0e19a833b140d2b0655f8aa115521b3c5594abf957e2a6c36b8a9e957f1b443718aa6957b17445414abb957617742e88a70957729f42e38a8a957320143ed87dd14e9) (ReplayFast.packedGroup 6 0x267c2e28c3d016231f44d58227131617fc30089a713461f9c2b9841b88da163a113c99f131e30f40588c7d1356072c2e2834f198203740738305132e0e5419283dd035a0d3c0918227083531f62e285f50bf2268c4c581ad00820d3c0914c3d83960c2234ec21f133e32d465389c3065a32ec4c9837506be263c4cb869d13360f7c16e8313040626da34ecca7138626ec65a821f133e32ec4c9837713160d7c4cb8375131e205c40a8c5b065a072c34c809918fa26ac0738cc101620c2c1e18cbd187a117434e89bf19060acc65689a29983171465fc1ad023932f64dd8c5b0d121a6404c83c3138e30f43f089bf0dce1a8263ecca7138632d410f899f1976264c1bb898b06ea263c40b8815065a072c34c85c5013217d463e89a3035a1bb402084cf0246157c05889bf06160f0c61e4cbb902e0cb40e58099012a075c4c7836904a6265c0fc82d517d1087e65389c3043e0dec1b8898f03ae264a10fccb5194e270c0e589bb0d1232dc4c7821f0d9a1b9c65e881a843f26ec65389c3196a087c40d8cbb197b21ac4df4cbb8e421dac3c988590abe19644d185f51355087e4dd81cb0d12329c4e18cb5196e263c0eb89930d32026404b805d00b6204422683c9138e1d9410f4cb987ba216a10fcca71386204465a89bb0136026403d8079043e31fc4df421f936e1c944c786890ed21b1410f8794996f026404a824f04b207e43668707137e2bfc4db4cb58fea26da659c39519630d7c1824caf856632b62af879a9957026404a836904b132a63ed8ca38fde328a653c5c5194b1f6c3f689b719471b444024ca187ba0fb422483bd1335327e3bc86c4993b0d642264c9b86aa203a64cc7ef136d325e1968808992b11ac3504c9388c6125c2654c9187be0c52647c0d30611323630f845d0b41322e392883c9913080c3634c878aee15e457e4c8581620c2262dc09b01321c7c3908c5a990717ec4d385730b8a026c04a881706be13a44cb84930ffe16ba640c94511fe022c05a80bb15f931fe3c687bc98fb17d42f889a308da269a63dc7db0d121c8437186a0834f069c05c811c90f323d443c4b03960601d263cc0e7062d31de2af879298eb0b5418a4c738ef20f9c58b4c7186ea0962637c0b905ed31b62ba8c6b8c421622445c88b00ad31a619a86a898cf0e5441f4c65874220fa631c57318c302f42c64c5f86a6202243bc34d101121d643b887498bb127c2d54c5b8f8226fa62cc3ab107d315e05e82f698ab1c8c41d4c5388da1a82582c0fb160931461f0885e989f02f40eb834905f131363448c4b8e4a1a8246ec8f311b90f5e22b851b091d0f561eb806507a92d8e1e68b629893149429086b2988f0d841914c4582aa1872621c52709113106293848e987f2a0c3678a84987b016c02e809b0eca1f0261dc6cd005a00bc48f86ed18731adc4974c37869230d60208122986730cc53386ed13f130ce36986d513dd30c64138c2f8caa2a5a616c5bd09aa170a320c191033a112231fc6410c7d30ae1e4830698530d444074c278be616fa612c3df083d308e164844498431f7c1a38b94983f17444044c1d83ba306e10682549833070c1824c17841e0c9a60ac7ef18271b744024c118d9a2012607c7df0d5130363ef880698171d9c42c4c098b8a203a603c7f3100d3016329867e98071bd44074c0187da2e7a5ffc9350e4a24b25fec5c510112fee375880697f30f9c42d4bf78de2201a5fac37710352fce0fc832697e317e440f4be987ce0c4a5d2c7f910192df61f38b9e96db171440e4b5186ee207a47cc1eb04a923361bb881c901b0f9c42e44158d9a1be45a8400181ba000420a893d101a039c4888ba506aa0d341a98909121a24641968be9065a23fc47c8b6116de0844200808912622db45be43f780ea0fdc44e88ef11992fbe0f58bed8dfa1ad25d2c80d01ce244420a893d000203745d28919172a1f7c4868baf16dd2f861f0885c9693127c361480d882a24f40008b4910192eb61a68b8f8fbe22025a4c34d0fbe2c94012802316912c961a68ba0901b249420a893d01ba23fc47c801f121a20344888b8f12322dbc1ac83ff0802022459287db0fba1f64496892112820f24183830501aa03340f681e5003a01ac257847d17392c9620a893d101a24445c7891901ba24345b787ed11fe23e420083ff01120d640008b2506aa24244988bad16fb2df45ebc7ed10092f060f586fd177f1cfc35a4bad88562f82592c415164a24f25c7c415127a0d4c5d24b25800222063f688088a6b14cc29a480d921a105449e800111fe007c406888112322e3c3ed87dd0fb224b4490894107922eb43ae875b00d6191406a859d0b421ac45924bad91fe007c42a86430c8a01ac0f686b90b320c2a5b4c36d16d12e3e20a893d06820004354488186822e3a406c415127a00044408919175a2504434880d12712ed636b880e901b0d043f9880d0dae24c25d6c415127a0d040008590966f0edc18248a186da0b242214881835a105449e834100022e8a354c7f31011106603a88811141105620a80e71222000406e8419166e0cb401280230d5224341a2891910ce2f544a089150fca0b5c5eb4b5b8abe1a0a354cbaf1711106600080dd082a039c4888bad08322e3c48c86a9121a0d9440d86cd004e00845da87eb0fd2248449685fb0df22d6a5dac36517aa245416b8b588d53)) (q (ReplayFast.packedGroup 6 0x271c6838e011b7216943488dfb13661a1c3978db31b0237b622e86a09b6726dc3438bc91a0e38042d28af10d2326dc36686d91b8a268a087c7fb128a025c04a808b11fe1b2436187d10d221a1c4d98db31346173c2af8d1f021e16bc32b898b01ba2c446f681489b03026c04a8493093e3602701c6cf0d4136e63fd87c50fc226cc6d989a3093e36e2700cc7f1a0e2f244db87fb0bf6268c24f86d91c021f446f086c29c0326dc68385fb13461b645e4849f0abe17fc4c585c50ff6187c087c4cd0b5e043c3424de18ed237826ffc6b30ae6171c67f4dfd8cb2347a6fdc5fb1b6537e63f18d6a9bef1f9c6294df58ba633f26f9c65919c137c63f1883a9bdf33fc3594ded86d6265a5e4cc7f104e2f226f5c1ad083d35962af85db08da131a6aec1d716552f265e48d65138626ac02c805d0be2193a5e4c61f18fe271c5e48d5d132537a6392883a9abb20bc4cd8bdf8742355a5e4cc7f1a0e35944e18bdf1af2262c4cb8bc907da20bc4cd4bc9932e271c6ae8bc91acf21ac5e34bc9932e267c0d68339105e2f244cd4d5d8ff2216c4df876b1bc12f7e4d58d65138631fc6ae805900ba187c32785f10b762f7c2f889c71ace1f843f289b313262f2c1af88711bcb1be440f4d679ace271a6ddc82f081536d634386d51a69359e4cf882f1b692f7e65a85f106ca20744358d67137e124c4db8bdf136636cc4db89bf1b761a3c6f0c82b137535964d5805900ba1fb46f089c70fb235946f288050c9e377c4db4de78fb222026f2cd5d0b8a16f407d85eb1315378e2e285909acb26dc4cb89c70fb21fb402c805d0c9e35946ef88069bc3209c63f4ddf8da21b744d989a30bde36ba6eec98b01f6265a6edc1eb049d34a63f78d289bb31fbc4024dd78d0e1cbc6294dd58082263a6e9c379088537463b489ba9b9f1fb46984dcd8bce203a6e5c5e71009371604d8095128e01ec27684ef08ee12da3a0c09b01321d9c3bc87bd0e8226ea6e0c6d10fb6201a691c7fd1a4531fe6e28dc1135e1954412884918fe26fc11789b699bb31dc4d14c7f8136026403c807b18fd328604c809707ba328466e844a9b931de44dd4ca18132025c6504dc78566108a6e2c8451b81370e36787f517bd347e2e78d1e9b83016402e864c9b5f1b3436e8dae9a1b359468689969b7f10ac1824dbd8ece216a6ddc9a3092626dc3b78db98db21b0a6dbc3dd064536d65c3899a9b671bfc5a04db18ede26fa6d7cb41134530a62f38c289683026c04a8b409b17026c04c8d8a9b5b173c24f8dab8abe131a6d4c6ef0bc22c626d3c1eb13261f7c4024da58ea2026c04c88651b471be43e04da1890a268a6cfc7ed1b3b195442c4d9b87c2216a6ccc7e719cd2cc604c809706e22cc26cbc2d705ed365634486a29137226c03a4d938dde20126c8c3dd10c5202e2e2880a9b1f1d9c3de4d8d8ef221626c5c7510f7936261f6885c9b0f1f6c3514d858b8a16b26c1c57b0ca616b26c0c4e7134535fe3ec8c549afb269c6bdc5dd101135e604b809506ee17fc6b14d7781ba16c26bac57b161135ce4c580d306de052a6b8c33b0b2135be0eb82329adb01041194d61813602646b04d6b8e5e20ea6b4c077128e04a405481049acf1b3440f886b06f626fc4c786db136d359604b8095065a0cd41a08993131617cc6b1c0d3029535863e08d5f8e3e20ea6aec07b00ee184c3394d5b87f2266a6acc3ab1aaf1f9441f4d5590d633f44cf4d539032207c1b288709aa3025c04a80fb1a9f0dac0a44d4d8ed2352e34786c29a93157c2f3867c96bb03745ae4d4785aa0bd269dc0b11a7535160d685e90cfd350e066830a9a83025c04a832d06760d4c4cb898b01f617cc0a44d3f81f6309a69ec5e7101134ee22e859e9a73037418c4d378fd2075c5934d3583ae1a9a699c5f9119934c62ee8b189a5f1fd442c4d2d8e3e1a82695c5f5103d34a63ee85dd15f1349e2ef8cfc9a4b02f417c4d238d9a1bfc38589b3131e1a1c58a4d218bb6347e2af867c9a3b02f468dc5e308da162a68cc2d50fad345e0eb82f49a2b0acc20e46a583ae1a92689c6870fad344604b80951a1f03ec1b181489a1b025c04a832d069a343259ac099012e01e403b8b35081e1122686c98b1a1703ec0a44c5f8fba179462f4d0980b2240c07d810101b12cd604c80971669341e02e80590c9d34163fd8c5c9a070d7c4c94d018406263a67fc45d0b1133f60d6867e99f71fec2b98c5c99f3025c04a832d06a633de0a4898a99eb075c17c4cf38b92334a584c7ff161133c636686f9136e26fc1018cef856608d2676c49309cd318e2e38c6299d717343f58c6299d30acc3ca4ce788da1622672c7670f75316e39286a2843f087c4dd86890d461c8462d89be99c715cc2c44ce18ed6216266fc6890e421a8a62dc21f13761a2435189bb0136026403d80790e3e316c4088c7e99bb0d944cb4c5b8e4a316c43289c699b718b441d4cd986ea206a66bc9bf0f7633563b38c7c99a715cc2c64cd18fc21a8a667c6d1136d33362b987d699971b3465d89b6999318842c64cc79052209c4cd89af198b0f845b94cc38fda202a660c099012a1b343758259131d32f61f08b9e9977127c65bc7790d85329e3b38c3c991726fc641c76b18fb1fdc61ec65910b11a763f08c8a844f15cc316858c843f26ec65389c3196a087c34e8689039632dc4c781d71326) (ReplayFast.packedGroup 6 0xad604882b481db00cc076420b806a082a252c0370949129e01b84a688e3009c2384473804e11ca021c021008515860498560808b00840224f0b8dfe34aa754c2771d513c261b88b369ceb0db473a4b3190ce2cc2722c09b1c8935462fc8d50977b00fc5de4c43805e310a620c02f188115be04d856e896f00fc25b44b3807e12ca25ac03f096912c601f84b0891b00bc246404d807201322b8c09b0ae115ae04d856a8adb026c2b640d78056035a06cc02b01b1036e01580da859b026416642cb81320b2a168c09905a10b4e04c82d2837b025c0de404980720122025c039009506e604b81b8820b00ec08241078076041a10cc03d0431042601d8108891300bc24442cf81320b3a0fbc02d03ed06ee04b81ba842f00f410b421b807a086a10ac03d0429123e017848e891700bc2454491805e12420fac02d03e907c601681f083e700b40f941ef805a07ba741c0971d05383e28d8e0e87af00bc1eb4f078e921ad2782c1ad068a107a781c04702913c0637188049dff127c774c6610af6355211ec23d07f2288c3fc83dd1dd2216a77ec1b708993bee2a885430f7d3be63dc85450f813bde3ef8ae29deb17ac4074ef3973e29c2778c37b10d63a22777c04702953bae3308858847b08f451187f91dd53bb61bd8e889dd73ba44178d9d14e53b462f58b24913305c4223488d9daa1df403a889911ea2234768872d0e56015a774c82d1dcf29e4772c77914ed3b8e2f588089dc311e422d4edf89061aea76ec57b14e11d163a1874500d5225e44b807484f709ec1314edb893e352a76cc5550d053b5e0d186849dab18cc769c3b3107d3b4641e883b07660ec431880569d9f0a5414983129d9b0fd4765c65f10b93b2605c83b305ed224e02b88e711253b1e3308ec58af616aa761c72310793b063118a729d7f1ee429287be9d7b06542254ea385aa1ffc0738ea29d7717e440e4eb98caa338275bc701103d3ad63438a7490f321e40044e779cee1a0a759c62318a93ac615a887b80ae21ec46048d391e2234a757c0b105ed234647288f511a13ab6385881a9d571c2c410c60110413aa60e281f49d4f011c0a04ea58ede30f2751c333062d3a86023860102913a7e311883a9d3b110c74dc39510793a663fe82070d261b1274bc51f0ec53a5638585f510413a4e32a8d8c9d2312ac2df4e8f8e16207a746c4790d653a1e32885ba9d0b11743534e83831e05c40dc4e6d8baa304a6eccabb100908f61b089a714ee376453e823d1d0a1b347368e89104229d436986cf14be29ec30082c91d0d39b67418a7114ee37647368a7c9d0b3a0c53883611bb229f453b8e6d1d123a1453d870710353a26380881a9d0b0d8419181f91d0a29da11ec36117aa06447418a7106c2376453e832314ee39b4225823d103539b63fa8e6c9d070d846ec8a7d14ee3a0452f8e830d9a1b6459c8a7a9d07269c1b08bd501f60c8c0fc8a771bb229f40818e8114be3a0c744881b10d6219c53d8a7f105a3a2e7298a789d13204411e8e87889611140bd81b89d073a0c40f4e859cde29d2741c7010e0e29d47378a7a9d031c2c6954e7f8e1620826ecc36117aa20046ec8abb01f617ac4ea4e7d8a06116a73cc57b14e539de2aa84ec9bb30d8473b832314ee1fbc107821117aa259c4d389231bb21b3456586d10dba29d452f8e7914162c944ea80f3008e393400e8089095211e42b384e89cf712a423c84ea9cf30d8473a4e778fb61f7c53a8a0b1ceb07ac59b4e7380d639c624186b2968f0edc22147618eaa2d1a3afc75f00d21d8246bc8f311ad39be34387f50ede1b12736c86b14f630f43b78a769cd71b9c6744e6995ee216c733c3e1143d39963fc87f71449398e3f887f3144939863fb8a849cbf1f1c3e18e5c881306740d08b1e880f102404184069cbb039c2eb85ae9cb71914321806a9cb3195c34185310b55395e21c842b06450f4e033806907a539560d0840a9ca7157c3b486d90e461e4a728c5c719c537063f78dc09c9f0c24182817f01b1393620080f70649392e3fe868f0fad3926521839b14ad2c6e58d8e47805e1ada722c5250ad5390e3438c529c831a3c3624e3f85ba0f7c1894e3d8e0e336271dc46d14c538e60ef86b49c6f188471ac7e70b1138ce16e8e318ffa2c2a717c46d1c5b01042654bcf807a2f3a715c7fd0fad38a6015802f0b3d389e2ed857519cd38962fa8bb69c471be435d4e2185ae0b5450e4e1f8fd61fa453a4e1d8be2167270dc983011138662bd87d69c2f1a1c3448aa49c2b1ffc5744e1383ae1a8a44bc8f3112d384616b87d69c1f115c2844e0d952e17ec5314e0b893e194c6aa4e09805600bc2d04e078b962c62702c7db100938063f88d309bc301d4076889d11de22aa6dcc2d705e9358606e85ae9aab1fec2d54d0784061b22665c7330d45043e63f8827021d329e4338b311325043e08789bf18fe341c4e38bc9136e187c65385c50bfe262c66586cd0df226cc3f0882b043d332e4e386591aaa026c04c87c11ac236e43f089b2994f043c4df8c7f1792341c66586f9136e1fec04d80991b72329c3dd4db98ff61cfc4dd87791879332e2d28db3134626dc3fd809b013201e402d807b00ba26cc343882b13761d943c68ccb0f7536ce3828dc48d230acc3cd410f98fe26dc6f089b7179236cc4d1849f0c3e341c70085a50d22043a6d9cbc9136e))) (q (q (ReplayFast.packedGroup 6 0xc5262eccbd1f8631727e8cf5106ca29627e1cfc30d1e24cc4db8a5519c22a9c3a886f90d66121c40c8b630b26215262ec57b1fba3f5c37c87510d66121423f8fd1096631747f08a4b14ae121437f87470d653f867ef85fb1bf6121437f882309d60df40244fdf904a29a27eec8590ede3f427edcfd10ede3f5e4128aac9fa320945524c1f9f423f4450d8ab7151a307c5004fd19fa2279c50c8f211fad3f667bf88089faf3f5c50b86f117ad3f5e7e987510d66121450486f517ad3f4e3668bd69fa33de47df8f791fa63f4441289fb0d1e27e27e8cf791fa13f5623f845a9fa70b5c7e88e1913e93f467e78c1f8696307a7e7c8591f823f363bc8aa89f433de47d08fc915453f2e15687989f9321644128fc7953a1de454d4fc587e20fbc5814fc385ae38627e0c825155d3e867bc8fa1151a3efe4128a8710b21de45424fa19f422a647dec825152621643bc8a909f773d2c5194f598b8a174c42e8f5907c23ee27acc3871e9e3ea47ac4fb9903a0d941b589d09f6f17fc7dac36b10393e867d08a1b104a3ece7d78a149f6303741924faf90b21de45094fad997a281a7d5c82513f53ea62ff8f8c9f430b5c2bd87d70d0e3e845554fa78abe13327d2c3ed104a28b27d1c093011e1a0a7d0c8251c2d3e7e34487d69f3b2a0c3298a8e9f3726bc00a8011002623127ccca8b13e63dec5064f9795523dec4fc4f958fee2a0a7c9c7f51cc13e461f78de09f1f22a444d4f8d86fa20727c5c1af10fa22da7c4c62b08de16227c3ca730ca629c27c2c949131205944ec4f83916606ba0b2c5750c4219f433f8535112222dc0d781650c1d3e061ca8db89eff3dfc1a8834713cd3dfe4f6834b140d3df67be833f0696280a7bec9e7066a27a27bdc34b1011375e1cb8dd69ef3195432c8a809e9f399c7a74f778b3e11542df4f758c462a5a7b9c5430a9a13b22aec93d1302270455989e30cfe19f40d481a50ab315742ac8b029ee303541e383069edf039c2d84f6d9eda27a41aa89cc9edb0d0419f89c89ed728b43928a289ed3179c4f74f67832a06e27b2c76100d6121c35c4f6394623d2c5234f6195421a745574f5f8df61aca731ce6310093d762a6854908b53d6e01f803b0b7d3d664e78f579e96273264fc68f0fea327a7aacf4f1cce3d2c3fa8a2a9ea70f841f68a1e9ccf21747a58e669ea33d2c5178ce11459312e70b8c4a9e9f28d45d28a1c9e9b1a243504f359e6a2ab43928a9e9c8f00b47234f4b8ff236227a4c5e91e8f157c02084cc9e8b020c33a4671805a00ac184466f8ce202143374f43833e041a79fcf3f1e83179c2f589d29e7f278c2f48a6c9e7b12042734f2988ee139a791cf291e453cee37386f11541013604a804c9e73167c2ce85270c9a05f40a584e300993cde79b89e90672272279bc34f066e273279ac7230e5e2a72799c5eb13b53cae4ec80e7144d25ae4b58f2b10753cc6797864d0b353cbe2cf81810b353cb608083249e5720f41d08623141d3ca62e885eb13ad3c9e2e8894a9d53005c7544f2597be20ec3978a109e472a2c2e989e29e4328342e88a189e3f019c0af4973838a25ca612c32d06ee0d7c4f08a2f035a309278ec9cb06d6280a78dc1d716593c4e2e786e1093e1fec2d585b10fa2037436381f904060ca45174ea9819a39b61848307050207c2721c48b0b3525ae4b5883a9baf0b5c1a18d16930f0f7c19b841c930717ec4bfc6ff103d25ee3fe896e92ef06b41a7842292e709dc0f7496f85ba0f7c19b8b0a92d7188c51e496783aa2c9a4b1c7ef1cd9257e3f38e4292b7171c78949578fc6375a4a9c5c919f51b2e3fa86ca929f1f64787401d927600724a5c92712ad251e49189529287246c4a7492b9226252a481c943128d23d649f88f491e724dc47948f1923e23c2477c90f11dd23ae48388ea91d324cc47448e7925e239a46fc90b11bd233e48b88ce918b24ac46248bd920622f201cc029007102260168ea8809b00a4026404980520122025c0290095010e0468042808b023402240438062010a022c0310089005600a80888027004c04440118022022200ec97f0039255e4b5801c92a7259c00e494f92be00724a5c9570039251e4c3801c91eb260c00e48f392f60072478c963003923be4a9801c91d7252c00e48e992ee0072473c9730039237e4a7801c919f256c00e48c592de007245ec947003901fe03f801c80fb01f400e403f807e007201ec03d003900e601c801c8103020400e403b8076007202bc8cf00ad2226467888880eb239c03a489191de224243ec8ef10f922ee47788ea801323c400448a991e222a2443c8f1110d228e47a88de913f23d445e489d91ea228a173c8f305cd225647988ba8d2f23a434b42e7918a0b9a03ac89f00e9224644e807480af225402b488f911e015a43ec89100ad002643e80089e331b5c36686df13fa07ac36e8a6b1e2f121435b4f158ffa1b22721c6d31c8533c619b8cf09e271f8c1134b3d8ff62cf2588c0331621375e36c8dd695eb1f8457a4ec98fca3b22766c7f91d993b563f28ed49e231ffc72e4b3587922cd26d9c5fb1b65069e1a281a68d971a3c3654f0f8fda201a755c37f1d5539be3678e6e9d430dfc7504f0d86c6393269bc6d51a6d303e19a8c0e9843174461040ef806603ba15cc09105710ade04882b68577024415d41af811e06ba060c0230181) (ReplayFast.packedGroup 6 0x1dbc52c5061953e1dac54e505f8d122a1a82ec37d06ca273282dc1f9193d41664938f8d120d415e1ce81d31b7141562fa84eea0a71e543c982ad0ab1414637c881a8d2b15dc34a87d6a09f15cc2d6504d81ce2722825c2d7073e3f3e05f82f69f03307c7c088271f9d41260ca8448915f0054008803c913f22bc44f825b071e027c0a850478e961ae2822c041099d40160eb8db89f330bdc40480b10b8a16727c0cc1f104e29fc5008f810ca2196454685f120462c7c40e80dd1f322a8c37c8ab515561dbc42d8af707c228cc1b28a5c9f33207480282d71bae29741b28fc314653e067c08f9915454016198834320093e6642c8f990df2410655a903b8ede2aaa7c0ca7f1402375c7c08331200b0d2451989e50bfe3ee27c0ca0114fe375c52e9005151a30045198fa913ca0d9440e85fb14de01047cc86cd173e0f740eb8f81088a0aac11b50059bae4012749cbe11499307e60f8e92a0531b7c5094c5d8ed62bda627c4550b85307e62e8c1f205240ec627503f8c5e18ac580503ba0520d2c6bd903aa07b0d2c6bd503ba0523b961a588071d771b7c53b4c4f989e29fc54c8ab70caa21747a583e1206a28cc52e89e506ca3aea627cee50caa197c32e8a73125225b44d68a97189e2a3c81d8aed112e40fc4ec903d20823fca821c76f15ed410605e83490c5e18ac445839d03a60bca81ec6550aee15e481e503f8bf2206440e86f906d60df45488a950ede39a281ec96d125221e40e68fbca0770fbc42d877f203d321e0e681d3190d40e62de903781ba04727dec2d71f79313e32a865105ae313c4ec85f9103a16f4196836b06fa03745138f5306293ef61a48d249f0b124c6e14ee59dca3ef27abc0bd19e93b9642e83e107ba0e1c7728a7d1ec6296c81a900113c53b9642e83e107de0fc477290351eae17142fc8f84a06b18842ba8ff29dcb2164772882514f140ce2bb857910e940c6315900a9f1b17e47c6502f8df227827abc81d1f7240bc1be8f56a05f3d2c50f502d9a422782815c55f0bd219f2814ca0113ea1954412902913f53fce2ef8c609f93194406e8b1e98bb3174749ca1b141e3a4c7f94fa597c2281a2c1c58300113a4e32a8fae98bb317460f8e9320563e947e48aa3104a2a727e4c34b17f53e967d28aa3151e19547e44fa59f4a195454c901f904a2a4a802d01f14b93e966eb8f4b1f4a2adc52e8a330be22d0a7d2cfc11bae17c440e885d1f4a0d94802502b9d263eac5004fd197c227b2749cfd11d2627d2814cd8d13f13a4e74989f8a04f3df44034fd198ba307c7e88a991546195481386cd0dd6408c55b50279bae29748088ab7203f17c440e83651f753f4680f8fd10ca219545478a970d1217c481185bb0d9a124c65b8a90a04b157c3b587929fa3407c7e886cd20462a8436a8aa8a04717c440c4fd1a03e3f240eb8cdf10b21de47e88aa91c4a2a9a7e8cdd710b21de43be81d70e2e3f42810c9b512ea2c0a7e8d02310b21d9c42e83ef07e23d2c16b8db905f20e7405890210be23874714859f103a1914321810f1cb6122c22a8f770b76067c33985431fa22f0c3de82c714a940864c089c114da408403a804111860ae411b5023865a0cc41a48b772043296c51889e30be603ec80785bf0a9a3c34339501fa0221bac80ec6df1535406e37a8a64a03317a480bc041202b06b40905013897a12ec33e50118696201a807c5f31a9703ec2de4c5d98ba352c32a89f5141e2a5c1a588fd152140360d78684a00708040fe8aee9fdb17cc2cd4c5d9a96317450d8fcf94022adc6c5c34b11fa2aaa62ecfed1f9e217442c8c5d07c21d9c3bc87511b161edc3dc9005058e391c8014fcf9f9e3fb2805c55b0cf93f3e366885918ba1de437d8fcf1b963f7a802c82514ad3fb65f08fed2009402635b86b3050607ba803cc490ad5401642c8767126626dc52a8c5d0ea21edc3dc82c72007396c62490029fdb3fb47e785e718ba1bec533500396c62152800c3631fff03ec1924d4b983e17c440c86f91a963ff654c8ffb956a2aac7fcc65501e13efe15989769a9717c440c86f90d9a3efc32885bb0926195454a8a910ede20946a58a929fb7080c64f4fbf8be2206437c8c5c9f43292c1b28a209f2f2ab42af8a6898bb21647ed8ce10ef22a9a60fcf791f42307c7cb8a7f1532286c5468a010b8e21747a583e11466297462e8f7b156d317662e8b4c9f3321747a583e114662d3452e4f979f7e2aec7cc8f79104a3ecc7bc8fbf157620947cb8d8d13f62abc1a58b949fef155433e4ff3904a28527f6c6cd1fda36344128805155d3fb6366880515513efe7bc8fbf1ef23fb47f94ff588ba072c35b4ff3904a3de47f98d8d1e9628b45a68cbd14ad3fce7bc885d1e960f845158b4d14a93fb637f8fef1fd93fc62b985aa9fdf171c2e78a5e9fdb1be462e8a9501e22a4262ec57b0dfe1be462e85ab093e03c45354c5d8df229dc7f08aa70c42348260fcfa11ef2307c62e8a8d1fd63eec5a68cbd14b93fae37c8fe9956a3eb60788aaa98bb3de41c38c5d141e28347d685c50b9e174c50489cb0dfe208c1be836b1ea93eb62bd8fad1fd22d347a58a029fd31bfc5098d0514113d6637c86b498bb3de462e8f591f7d3f9e1f68b0a9fcb1bfc40c4fe385660d0c20e4fe18dfe299a7eec37d104531767bc8c5d1f7d3f5e1988b0a98bb31747de4fc387da)) (q (ReplayFast.packedGroup 6 0x2344d4900f163e26240a8c0dd0241000e5ef865f0742415c3188ed505ae0a3c43e8003116205441c64c0fa1862f7c30f900510ba2f7c85f8677127a303c48850c397be187c802885d17be194432c86770cf242fc860cba3124a403c48250bf97be19dc147880913013bce48490b906860d2452689d51f1a3bca85cc965134a248485aced510ba0a3e32e865f17be18c482b8b01051e2bb2484ca7d06963aec4a7438ba13a0bc41f883ed07de0f841c589f113d227b485a89ff06ca2d3440e85f113e63b544a6898d21722424576500b8c62402a484c909131a0e845ef883d0c6242fc58050b98cb242e442c50bf8e6e1cec4fe86f913ed42e63c089f8a16b22741a683ed07de0fc44f8888d93d227245b68859129a24244c6888d215f20ac4fd502f914e2bb429d80ed8b6216ac05380ec96db194432c900f13e522761f689e907c20f7444e88b58bd62e6a44ec9ed13920d8c5cd85d11ffe27ca1c5d09d05e20e2c196889d215e2db41f68349065a22d47a98fa9139922d61f090b51f72206c2ff85fb2176274c32c890513120f841f783f107422f7c76a883d0c6240bc58088b4a05f1cec39b902f13b542be1c5834907c229344ea8f8d215e29c285bcb0121722bb2857c65907c242d41f783f1134a248442c888d216d42b637c8b4c913b0bc484e838b06920d2c196889d0b8a29f41f68a3113c60f741d08bdf0c3e3ffc5458f618b9e29b4854882b1ec12276178909d071603061a5834914fa0fb451889e30e320f841f783f107ba0b5c1d08bdf1daa20f430f863106920d2c4f189c1130224f453e80c10bfa29b445a889d160242b472cc1d305f522d645a8aed035e22962ab868281830d2c1a489e31382260449e832d1ffe2a2c85781d70e760bec580887d116a2bb445281af018215fc72c50af869629f44e08981127a2a8485790a90162166c53682fb08ba08ac0e982291602133c85ec55715d91c663288659201e2a2a1c5c3e107da12541c585c50e3226745a189948e3312541c585c507c20fb416b83a105ee3c6c05887190ba617a485e90a78b3a3b2630f8bde912b02c470e438b87c20fb41c5899d134a26541b2881d0be20e3e4d486591f450e2e1f083ed07ba182c38c825b006600c401a895d12aa04841b281a30896206c15586cd0469096e1d082d71d92415c6dc8b5907de0fc45ef863107160e3c5ac8ec90c62222c44b865d112a0734853825aa17b288c5268a7514e2297c1b28f0a8e33182c38c50bb8be217fc4eb50b98cba307c29a86311f161a0a38cc3a11b72073416b82f720ae2d641f783f117be3b5441e86310716222c43e8895114a030405187d7071e1c6412d400180460084000811ea16f20ac53c50b592ba25947d48948a167288c4ea90a314e142c624286baa12b03ec0a3469786c6425224ac3ef07e20b5c1d08bdf1daa187c318900516b236e482b82f71e360734449887d0162229424a85c50cee42bc2f580c1000a028c3eb80030d2d42be2ce8a7c8d2f253c36f8697214f223442c4495a00a0b5c5ac905710fa22941d082f701622c0478d83ef07e22e6c53e898115422bb432e859d0b4211742428a6d0aae42b40598041214e125426450ad94fa03044f180a3013a17cc2d68a8aa00b0e844e089a5200a26c45cd85c50bce42a44d050ab8ba22e52854c4850b35429e6dc9057039a2bf2052c57f014a16b2852c47f0b350e2e16b905705ee21f404f88b102a10a3e42d82d707420a3c1c550a38bf2352a850c1cd1f79427e2bc80b70b19427683982f0a13714ec2d550998cce045a84bc73b0e722bf284ac3dd0cb23ffc54550738c5a2f7a835c36320e5307e32e906a88cb225c2328aec977f17745cd42f1983e0bc45df50938d122852848ca17211f1dbc509508d942a1dac50b507f8ed6216a7c0cb9f14192efe4138a1a88cb222c232887885e33e0483f8a0105e227945df908b94ba42261f0907c977f3eec55b80bd06920b5c5df82f69fd740fc7f98fbd8aee15e443c4bbf817a177c1ca8fbd03ae2a8c7f581d7154642240e5885b15561dbc3bc8ab5177e2ac2844c6f9210f2ad4840cbb915553fae1ee83ed14660d945a684470dfe068c61b8a6e9f77177c5924f91838e0982178ca011f760cb4198834b06862adc52e82f11466042c4e2898505ae3e3440e8b4d151a171430086590ae629bc7f58aa303ae0bec05b85ab0b5a126c5cf841b87e23e42178ca011f760d2c55b833114660d0c52e832d05e23e3440e8b4d151a171430086590ae629bc7f5841b15453eee5008d7b156e3eec52e83e1210242165cf8a8ca10341e4519897b15553eee5008d7b156e42040eb8aa31f1a2a3432c8feb169a3eea840cdb9140235ec8408ab6a10728cc5b8c31510ba03745b85081872a3e34546865910ba0df4208810b07ba0fb4222844714660aac7dc8b4d025e1b3419481f9046141fe4138c1ea0fb0e5c782507b8c023f9283cc5f91f6941de32c904ea0eb413c54550738b0a3ffc55d5071811a024411b506f8fa22ca2836c28d052608c2232c57708ca16227c7c2d705ee02dc4c089c11d9f0c547678f8f01dd161e0eb8809130227045508a8b01f6170c2de84930bee29b42c3858908ba1ae22c3c025190e161c2ad84c9045a131a835c5350cf941a64cb898b1aa226aa833ca871f1a277a832c76f14a9418e5298a550df2) (q (ReplayFast.packedGroup 6 0x2bb481f84c9073a074c545857305f602dc20d45878b0e209c5004db995da415c81f4da9892613322c3c6771ef615764138ab689930f741f08fff06c6296a114c25b070e08a42648f4b1ec627a481e8a22899313244ff89f10bba4322264c4c918de0d2432e865f05ae177c05e83891f762adc49e898114620fb457b907d14b621a455987770b0e2bb2264c4c90cb2197432f903d156e28c41f6833115ee3e3c1cb846594b621a4559876f155108a612d822908ca36a4637834910ba0f841f78fbb156e296c43490570bbe042c2ae446588ca36a64ff8fbb13e111962328c6f9da229f21cfc2d7073e31ba232c3490cba197c16b85df017a0e246d4885b1f762adc49e898120fa296c4348ab30eee427c82b904b05f207342324da9817a0d2432e82d71f7624f44c08faf0b0f3fcc85082f88447088c3644229861e096c1148a01131a25344ff89f1139217742c3885d10b20f741f089ed06c621a44fe87751ffe27cc2b9909f0837106c2d645878bba2724328865913e603ec2de85f713de36a44fe88691fb108a612d822910ba0f842c388b394fe29f4526834b10d229ec34bc6f11e1d161e42e83e107ba0e2c7d1885910ba0f841ee830f1ef62adc4c089e314b60d8c4348ab30eea427c20d8fff20e908a611484c99dca29f2114c65104b608ac264885b04520e26049808f0d0908ae2e285dd1576352c4f142298cb2194416b8f7b156e278c54580fb0b7a170c2fb849314da0e241cf80bf20960bec1a1822b0452296c26688690abe2aca1c4cf7b13c62adc32c865105ae0e2420883970686375c4398db905ee2a840e587510b0d0e267bd89e30cb20e2481e8a8a8713197432f865101f616f42fb8f7b156e260452d8a6d10d22acc3bb855f112e0e22264c3dd07c20e2c7bd8a5b0d2e278a1c5c5dd14b641ac4f1438991664032178c9e513a221a44f0425b85e2096c2648389141e195431183871e96217442c8a0307e20fbc1f08a07219e28444b5883f216a0e9481743898712282c1c589e6a1af1534865438b941e195442e83e107de0fc41ee8f4b14062864311838712d620fc38f8273074a39cc1c590d386aa253a1c5ca0713222544486838b13953f2e3bb8fca9f5f0fc41f78aec916b155c24d84cc8993096c17883891416132445a90d31f5e42da86ac5350a761332817c99112a2243439d902ea1a7187c32886590cf219dc50685f1163e387440e80dd01620cb4094811d1395259e39d89669f870b747e150c587c2433245ac389141626444a8890d107e20ec5c383a3074a281c45a8f4b10ba280c1f883ef216a40be5808aed022e284a45acb87140e19648628a0d15ee17c45a18a028993096c50c82f113ce13241aa88b48993272c50c8389141626444a8890d099218c431990d31e96217442c8a0307ba0fc41f783e1140e0d8c7ff8f21141a40bc58083a3107a1cb485b50d38ca2196433b8a0d201e43267be88088993272c50c8389141626444a8890d107e20ec5c383a3074a281c2648f4b10ba280c1ee83f107de0e2e1b1838b218f3ffc7904e738d9a1bac37a8a1117ca2822264c9cb13ce194432c8a0d201e3df450986df129d0e262648a0f0aea1954316885d107e0e2430744c993ce4324869833d140639cc50c84c9218e2172869ce7321a6280c1f6862d10b62174862c83f10760e8c1d290c4a1a7272c50c84c9173e21745068651214539ce864832d13ce3dfc7be83551ce6272c5cf885d141a194407d85bd0bee282437a8d30a1a314642b54e7387ba272c316883f10760e5438f8447088a06dc2ee8993121e201436686eb0de21bd45088a1714120b1c73950cf969a1be484850cd873637aa864cbbf14321324864885ca197264c0088015002623ba864cbbf143218b441f83a5074620ec264885b218b197432f899112a224348628aed16021cac85b50c78cba197c3168b87140e20ec41f83a5074626444a8890d216a2c04576885b218b1dfc85bc82b142913261f08a0707da280c1b283ef07e20f74316899112a2243441f883b072a0e8c1d28447034613242ef90b516022bb432e867ea16b1ce439a8a11215a285a264c3e1140e18b44e58f8d141a19642e3867e8717307c44b90b711661444806425b87160bc4757825b06920cc41c582f1099242d42398a271f6e276285ac25b06960bc41c58f749d8318b47604f759eea2f7a12dc38b05e2096c757c47313e9096e1c582f104b611cc4d6896d125242d2229c88f11a6114a12dc4c91d5e11cc12d4f839f46307c33f889702ce3e0a12dc3ed12da26b45138fb704b62762757c4c908e63aba85fc17d02953abe7578a96a13b29dc3b78a7a899341cc53984738c462f7a229cf9915da155c24d84c90b56133434d845308e513262ab849b09913e660c6865715d93bce34386d50d4d3abe1d082d717be187c7cc438ba13a0bc41c58ef313e23abc85f885ca187004c46f50bf865a19644f9900516ee27fa802cf7d069a2db44e44eaf90ba19644f982d707422f7c30f8677101227fc7578e1c9de73bcc802832d06620d2c1a490bf10b9386e4e1900f1ffe19b433583ff1c35430600988f4a17f196438c90bb10391c66518871913c54016779860b1daa303c458c85d00070b5c32c800316b20e344ca89a90be22dc21c6ced505ae0a3c019831512a9000e5ef86790cee196432890c10006) (ReplayFast.packedGroup 6 0x5941d0883305ae096c435838b0ca219540018f79135e2a542f882291b16276440f900f1e72289c058833105ed08a632a89ad12da24a432e83491daa25ac14740038caa21ac592839d04520e341988002871b2f7c32c86511d9236e432e865f0c6218cc42d83a10eee1dbc576883d0e6e24c458042298cb2194449c89bd13c22a24114900f06620e321cec659217619441f6905d1d920e745ef4ec9929225548078968873b0fb41ee86590c6619446dc865d073a3eba6dcc989132a2e8e80789a8845308a44f04b258caa0d240018bdf07da0d2408586590cba194430f86310cee19e45d18db91c36255459289689c373b947d74db9932a2c944d445098b763b2422fcb1f1c3a02a4284438b82ca0e2c22f847312d9117e22f88590eea21740b2838b12d70e1c5ef8ed512d618c43118737125226b47e24d8b86fa11cc4ec445f84b603040b2838b10d611cc54a438b8182096c0b2838b08bd227e049855888bf21ac42c845f113d0e7630f86310b3a362c058839d1601362e48889251ffe241244fcf4b20ba21ac44f8ce110b21dbc67ac82b1549227e42e83dd1e9628bc4f0889f1ffe2a2244fc9e110ba0f7467a85ff137a24e442e83ef07e225fc5538a9f0ab7045c44b83a117be3b5441e86310e76222a1c5c0c104b621ac42c838b08bf25f43b78974871703040b2825b10d6182c44f885907161dbc3ba8ce11b7221721c5c8591e96217416b83491daa0e8449c89bd145e2a241b285f10716207c53586cd0bd2010459682f721aa07340598faf10f23b9422f855b099d227e42c8f4b10ba362c517899512aa33843ba889e9b17174c1b28d8b006e00cc2d84d8b90ba21646c58ce10eea1dbc6dcc9b5113f0d2459681cd20ae0e8416b82f707de0fc476a889f1f5d362e1a48ed510ba21641c583dd19eb29ac7898aa6871717ec4bf8cf512fa0e2a67acf1b0ede2a6a1c5c939137a2a9c54f81171a6e3ebc39c873b1601059606082d704b60594500886713da0f841c586510cb227cc83e89c90bf2428c4f4832f16e1303e0a3814902f206ea1c5c8671fa1059606082d704b60e2c6c58a7f02ca29741f0834320fa27945f08659151a303c2fc908282cb21ac55a8db902ca27946078a3320762bda0b2c86b156a42042ef80bd06921964546865d10d62ad44a089c5130a0b5c1f68faf02ca33d4537855f0de6386a67acf0b19ea2a8a6dcc86b1fd1362e4338865104e362c7578db891b323642524f4981f617e40a44d4f81f617e46a74e1b9dca11a4822438b8716386c54c86551e923d865f08a5c9e9303041c58e1b04b62a644358ffa9dcb0d241cf90571601386e12d80c110ca219c6c58e1b1d5f0f8472cc3971fc5386e12d80c110ce21946c58db994a2195483288589b172a546628a5898df15042b6438b8182096c1c5882705ae21745cf8651151a2c7c06e8c6f13ca403c5198331062931be42d903b156a21ac845438b81820e2c12d4c0f8ca21964607439d85ae0e7472c488da01e2792264c5fb21510e2e1f083ed111a1324328865910ae0e2c4338a3313ca303e8518a8c871727441c58e68911b0f841f6810b0992194432c8857111a29747348a4f0c762c962f88b1f0b760404284488d821621ac4338165156a28cc54685f1163e16ec40f810109261b34284863d01ae167c2698f4914dd14262f88e1d0b361e4406b84550c3a019c41585470a111326264882714b913264358867156a33844158ab082cb0d944338a3281830594264888d099205940608f749213121437d84958e7e1aca060c16517be13244ff816504b620cc437849506620d2451889e3065a0e8430f8e1b151603042e28f60818313240b289ff092a0cc41a4871910ba16140604495892a22368398a7c892b12544ff44c982ca13241a5888d113b41cc4f8488d89920d2c0b28eaf069640141a6833510ba0fbc1f8888c89930594264889d10ba2e6c33b8bde899305945df890902ca125676a8585092a303a232caaf0d122a82178c0dd0629059612d846510ba0f840b28ab714b621a45598ce11f810536312814d0c1d05962328f4b04b605944378a331da227941b18a0113ca3d2c519885d07ba0bc47ff8a8c85e30d2c855416588ca21741f0825b02ca27b443489fd19c23eaa0b2c34b17ee096c23281651da20d2c42e83e107ba3d2c17884c9104e19bc7ff836311fa2952287c1af112222da17dc6830a1e19fa0b2c34b08ca21740b2825b1da20bec1a58bf69167352c4ee487784260c8a3c8c1730156035a17dd0ab05f511962328c31156d161e01b80311f4e2582264ca1f10d228ba232c4651b162802232c65508ca209c4fa44658696201c36f882715210bee1f083ed05e20bec4348a4f201e3d4a20dca1f13a20e2e8078a4e85f70bc4114ca2f201e2a220b2c25b04520bec42e83f107de0f841c5898d129a27d44ff89f10bba21dc0b2438b90ba0f84459885d07c2216481e8465156d0bee32a89f514e640f454b422984b608a42c3885d07c20bec50089ff13e227b42ee862f10d227f45928859131a21741f783f1129a1dd444888b70bba0f840d78b190f221a0a17dc2fb18de0d2442e83e107de0fc442c8fbb156e24f44c089c114b621a455987751b710bee42e83e11166216442e83e107de0fc41ee8f4b05ae40f455b893d1302270451889e314b60e2c4348ab30eea))))) (q (q (q (ReplayFast.packedGroup 6 0x50c483513f805200b489f51458fbe2fea8a1c05f005600a488e51418bba23d25d0c347174144fe1648258a27b187c41f513b867a38ca5b8c7f916e144e61598e72a24b03e40dd473183ae240447d801f0e624494594513780c200a4016913584aa096414c82cea2671c7c3c942fd83ae0bf2898c2030ffa1b126dac00f001a002c38388e91b6a237a897c5f9225b0dfc40e512b85661dbc3ca5129805600a484a5123a2460072893c3ab05ed4496345868d15f9345e1d58d16930f0acc4c35123a1aa23a2890c49f0d1e440a88fc5cd161144760a58147032206ea637c02f0052018c2758c6f09dd446e0d68684a2331b4c3438af1893e2bc288bcd1f00393d1e24f8f46a22b18b45c3511388de119c57e51118c5a20fa887c5c7221b15cc584510b801e00340058d0511d144263ff8b0ca20f06540dd51058cb23d3a881c76915e1210639d83ad108136560ec8d94a2031d2c3a4806aa1ff0ddc87ec0d3060d43ee03380650ec943e63fd85aea1df1fec87750f78e0a13ba87ac49f1e2143ce25084a315dd43c61e783d100d543be24f90ed8dc21b1a427c5730b9a213a875c455096d43a61d582f4a1cf07ac35a50e58fc20eac1a181d721c9337e3f48cdea1cb1a8c871c7d305e943861af835d1e45437e0f5874b0e920c14184817f00d52bee0e88afaa1bb1fd473790db90b636de0fc8db6a1b31f841d8873b1079435634386cf0fea1dbc86a86c2a1af0d7c19150c7806e431a86ac76f0fea216429c90d7006e216c86a818d0d9e1a1c39787e11fb2106446d86a10a72114432c84a4a18f2c0486350d78ede1b3c343872f0fc21e4c25d86a0a1ab0a4473750cf86de2cda864c1970209431e29c818d15d942e618a8291062d42d62be84970b5d42ce05982db05ed42be1d583450fc20bcc17a80b901661f4c16c86a30d4e1ce439d846315f942b643590ac971b16742cf818317192c8e7b88b22a157011c2754aff8d1e2bfa853c6ad0d5e14b2850c4810451427e00980150075198e3318116a11f16fc2a68bbca11717b42eb8a8aa107153c5de508183ae11b4779507581ba413a835c093011a133c4d0506388ba0a3a81fc5750c1d40f616387bca0771b8c4fb502f8ede3f62814c0bd023d403637a894ea00b0d1462b4ffb89a611542454ee58bae3b9266fc1d719bd3fa642c8ce10ede2a927f1c5e110093f6604980910f312e0e3ad8b829fa333845574fbb8e8e00b401786b89f57370c5544f8f806e00cc2d74883912e220c0214f75846e08cc14482b88e6311bc39886a49e932f8452c4b2586960d0c52d484f817a163a12dc25b00062c944278f490caa283c4358a0707c2216c5098779216d3d264358fa49dcb127c36187d10b5524361a790c4909f213c001899112a2243450b8ee50cbe19747a48f170eef1ddc42d4f498cba197c4c88951121a0fbc78bc8971e2e3ce444586310e6a20ea79cc633074a20fa772c0031dca285a78bc3a31e271cdc41e410da09e04346694ee5a11e2162592c84f1066000c12d886f14323b9450c89e7129e34c4402832d1efa0d545928a0a9dcb40a44f3484f8006096c50d884f10ce3e94764c655104e283a739c34f035a1082427c0031432286c4278a0b13ce096c7398f7f10d2285c3788d309ce7000c50c8a1b109e35ec5054e1b8bee352a6dcc20317611a4e34981fd0d89362e22b851b0915213e0018a1913ce213c50886eb1a7a201c402832d1efa0d54592cb25139534f67bf8806909f000c50c89e704b6213c1968f7f1efa0d5443489cb142e2c9400189e70de22012592cf21218e403c07d840107fe435c613484f800628644f3825b1a7a2864592884f1ce6201a69ecd3d14112db61f08dea964b12141148a0d0cb22e7c42c83e1140e21a484849af9e9210d47ff496b8dfe3c5a458c49f098d2276443888e8ab7127c2d845098aea1622229c497073905be0d5816f0cfd106e2428228851f02c42d042298bde166a0b2c5f30b390306300897e80070594001889d0006059406082d704b608a414789fd10d627b442e8b9f0ca227cc58f80dd083627245b689e9065e0c5220dc34521990a3e23989f510b61dac85742298182000c0b2825b07da0f844f489ed10d60a3c4e48b6d04510a3e00180c104b60f844f6886b02ca042c11486510caa19644fa89f30be21422114cbdf0c4627d44fe8ce1215d000e0b280c104b6000c1149073051e217432c865121660cc485c438d8d6a1ae437f8488851f0e8416b885d071a0d2420d8ed512422594147422987c208a48398a4c871b0d2462b422987da21ac11486510cb20e345ef862d21650e3620d838d20e6259220dc9a50c5a177c1c4438d97be1974318862d1242386a114ced507422f7c41e86310c5a24844d2896514f61cdc5cc8fc48007059441980c104b6000c43882290ca2195432c838d08a622c41a183310835114e32a834911610e361f08f5314a2293c2f8900f0a1108a6114885d07e20fbc1f08f53123226744ae89d10bfe0dac40f86f914a6156c52a4229845221721c5c4850b3d08a61a4822910b20f8476a85850716207c2e285f10bf6293c1c68a4a873b15f42d5438d87c225744ce891917be18c41d0883d00820fbc1f883491daa415c772845287170f844ae899d1232418c52a8d370e761e0439c8fc484530e8416b881505ee02c485340038182) (ReplayFast.packedGroup 6 0x2c05188f50fb6244c3f981130b8a107440445338d0a14cc2b042f188c22bf2051c0a31236244c1f3800f00160034178890f005600b4184837711d60c2c1ca841d1bd5044e48987f90016003400782f1121e244c08982dd119e45e448187c9005600b4185914718cd45e6015802d07860c2a089c2f1121e028c48d89130056003c006800b005a044c1ef88cf06160e541e189031c52451c49187e3107d044e089841d85e2243c1968670844b1f8c313883e82270bc448780a3123600ac007800d001600b4089893f06120c2c1bb83951bd623aa089c913062a0c4c178890f0146246c015802d06160e5420f841d02260894407515f8aea189c2c642f18146244c178892716fa246a704c2b30abe1e620e9c3a703a60bd2354ce29128d0bc670489070146246c489832f001e0034005915f12461fac17885c50bf21aa447a42f18146382448382f101f2017c01580290286441c2de51778caa2e928bac5f30b3d0bc67048907001e003400582f122be251a178c0a31236244c704832f22ea028c48d891307ce1fe402f81bb1c12241c16a832f005600a41788142a2eb1fac3fc8907001e003400585c50bf2202447a4c9185aa0cbc648515f8be638a288bc5390d8542d63168d589f9f189c6ac43a98fd60ea47e74225855607e4014802d0d9a0894129890aa167199c24d85aaa0b3051c0a58f9983220422771c46700113826007800d0016382447a89130fe63b42704c91305aa028c48d832f001e00340058e091206315c771894698af0eac3f28c569dc7244c051891b1dc60f941f1800b001a003c704890307561f941978e2922ca17142fd89271f32247a32bc65711493e6607387ff05aa240447d801f21660bd418b90b5037e21e47cc8aed09363dba771c0a31236002c006800f1c12240c1d581ad12260cbc20f4e098016003c0068ee30146246c83e8e089dc7028c48d8913001e003400583df1c1320a44674c6f903a2064380838081473b8c005800d001e028c61dc82912051a3605e82fc81470034005800f1dc6416449f89130d1a251c704800d0016003c0168f0911de38a42ff88eb066617c449386590bf6247c2e282d50c3e31bc46f8c3b0082196407387f9120223ec00f811f22d20c5c85c88b50b5a42d405181fb15dd31be007800d00160dec8b591168d1b416449f868d001e002c00685db11e21714637892f22ea177c4754c6f805e00a401686ff18dd35761018ea28d1b0034005800f005a3b8c82c893f1aba23ac489868d125e00bc0148f83129645dc8af88f10dfe17d4637c6bb09de20643d58c6ea2ef3b8c007800d0016195441788c4a2bf0034005800f005a3c2447787e50c5a00bc016883b1a421c7c711893a9f0719648874d5d8d1a24bc006800b001e00b47719059127e3c2447787e512261fe420888fb021618b46ae85f9124e15cc32c8ecd173e0fcc7c1858c9abb416449f837d001a002c007802b0052051c0a5915f034606d44358109003a3c2c48f855f0d091a36006800b001e00b47719059127e3c2447789131aba241c1be9175123e1a34485916b003a425e3168df88d1b11b416a890111f6007c19881d70dda2ca417e86a50d1a1a2c05f80b7212d45d61be800f001a002c300917122e7007486a8932a2e321ac38288229abb244c006800b001e00b47719059127e3c24477893321aa24ec6ae890b06f645ae383913e9abb02f43f28d5ca0b33b8c015802d20b2243c1db830aa0b3244c82c916aa2df1df444b516d805e00b48b6516b801e003400588df22d624bc017802d22c645b636686b6a2d71bac8b1c3350fbe301a0c5c7f907ea0c540c5885ca0b341648a391629e270ec478951698ff20fd40718314a2cf17145cd5163a0b2244c8b1800f001a002c2c885e70bd623c4483870922cd164619a8590a2c70cd43ef87f9001e0034005801d22c6247c377894ea2c7003c006800b003a2b84497802f005a1c0c6af86baa0b3244c3fc800f001a002c48190591da223aa8b0c02f005618ec2d0505992260cd43ef800f001a002c1bc9059003a30e478750599dc60ef4014800d005a0b24611824f07f6086a611c86918453b8e48989171dc641648b08907001e003400588f522c6240a8b3c379227d125e24b8aeea2c70034005800f22aa23bc19a87df07da0b743fc802b0052000c1bc831501ba2ff40a35161801e003400588f512061fe4007800d0016455476888eea0b3002c006800f1dc6240c489915511de458c82c833322c2252c885894722cb17c4714510b8fd640d282cc00b001a003c771890310ce241c82c915f0b8a18042ff891f2216248a8b1c00b001a003c8b188c4a21715cc32c910aa2c70034005800f1dc6209c4815161922e0fb416e9108a2bf00ac014800b06fa3e340a58147036a04228aec8271189454631a883a9dc7245c007800d00163b8c477914717bd3b8e48987f90056003c006800b005a454418488f5065a0dbc3ec8ee311d5456e18484250615337e07585ac9197187c70443b590fa232c1da4c398d9a00bc01686e318711b9e3738cdea2a300ac0169150a2b31f6440351578ffa0cfc5fb5155805600b41e4830aa2a719c4487515186e20c228a7c3f11d9545363ee8cd2a29717dc2de4d1f8ca6347a8a4c21107fe0ca28a3c00f001a002c30f862d1c12251a089c1a301ba00ac01485c50226)) (q (ReplayFast.packedGroup 6 0x340058671119600b4497800f001a002c8b591229217435400e46718e6200b4497800f001a002c8b9800f001a002c46f873121ba00b44978671122e3c6c8a946718ce200ac0518bd51c8e037449f91710bf617d489f89228e6300ac86e802d125e003c006800b1206455447787e90e6241dc465c88111e91cc6015802d125e0034005800f22aa23bc3f486710146242c49f870b10ce23a440e87f50bea180412d8c63119e36d45ea4671a1ba003c006800b11961b34338880f11e91a9622384430f6621b2338c8cb123e00ac86e802d125e028c007800d001619c447787e90d4a251c8b2916d124e1cc46318db517aa245c3fb80029b6b0034005806098c7028c0058323064e10040834731801e003400591788d4b0034005800f0ce223bc3668c6311be00b4497846d0fd21b34007800d001636d417e86a5003a02fc05b87330e61318e016892f08da0034005800f0ce223bc3f4916b11d2007434389570d42240c390882511e50bf60eb82fd0fa62ca2465c02b119624fc59c800b001a003c0159077120600b48b9892e9197318c48f468b88c61a2c353402b801a002c007802b11ea00b449788cb12461f9c86e888097e703745f9503783f20952631c02d125e43748be490ba1ba227e366880e80bf068c753402b801a002c007867111de028c46589231236227c40d802b11d6017c192832703f2242c478870b1bd5242e005800f001a00b449781ad017a30dc485870711d239bc00e405f835a02f486e90368057227c40e88cb124600ac014912900be318c493489f9196248c01580292072249c44f89072286017c631c14101ba3eea44fd039124e19644658923001e0034005917b1206219400e867111de00b449787e71236437405e81ad18c618bc341811d001e002c006867111de028c86e80dd01ca0c941ee81ad11f6007c7828421074e0abc44f50399236003c005800d225223ac0d688cb124619c447780bd22f6240c432801d2072002c006800f22f6240c46589230c42457281cd0dd001e0034005867f0d0a19442af88f10bea40e28bdc00d0016003c33888ef1196248c85a891a9197246c465917aa2ff03741ee83249197003c005800d22da23ac8b289270cb206b4465867ea2f7003c005800d11ea003c005800d0ce245ec4a590dd005a24bc71485ef123e45f6374880ea2f700b4497800d0016003c47787e921ba2e5202fc0a300be04bc0dd819306494376007800d001643744a3917b11ea00b44978ca911d145ee196800f001a002c33888ef22da23ac1a483451216250c8bcd16b11d200748b28927001a002c0078e290bf6247c24f91791206458477488c4a2f300b486a892ea2db17fc7145129a252028a86ec32d005a24bc051800f001a002c723893f0ce223bc8b688eb06920d14485894322d623a400e876f21b945b6723893f065a028c007800d001645b41ee8b9f129644a62fc9128a2db0cb4051832501ba03ec89fcfbb124d44de24f90f8a20706440dc507790ce206a7ddc7f720ed391e016892f195224ca711c7ed1631061e2b985ae830b06140c3885c98730e8441e493b868e201a49bc363083b03ec5ea40638b962e52030c2150106041a016c02f005a107449f806100c624ec3a88e2280c7003c005800d083a24fc47480611f7624dc017802d0f1e1da403186bb0e3e30e440d8867123644dc89f4c39805a00bc03186bb0e3e01847dd8937001e002c006841d127e23a43b480a306d20d9446f8e471235018e20e893f00c23eec49b800f00160034474876901461b3438086ff11be247c03183651c12246a031c00d083a24fc61c87011bd61bfc48f800f0016237c36680611f7624dc474876901460c9c2af806310ce246c159879880c71a3c031881d0b8a45b42fc9102a2db067406e800f001a002c46f88ef11d6041c1a4804122ca40a449151478fea096a6f5c2a3042930e661c891b0f1e01847dd8937083a24fc051802f005a37ac35d871f228e0da489b5147801e002c00688e90ed244fe46f8e4785661b6c3ca4deb80c23eec49b800f00160034474868f1872246c20e893f00c623bc05186cd0e021bfc46f891f0686391c10a832306560dac47580411bd6040c881c927093e440a6f5c00f0016003447580dd1bd6041a723c91b001a002c007806311de0d0c48f86cd0146020c82d832306560dac06e88eb020e01046f5d1651246178c8144c3980c2028c20e893f00be00341b2886706460c94744881d042a020c14c844b025e06e2030c00d0016003c20e893f00c623bc017802d12061f9461c8e470e0223a43fa825b119e018435c4c39801600340078903083a24fc03188ef014600bc01690ad1c46246c489c71f15e51aa6152821480c7028c015802d06be0c22030c06100c620b44148762883b24cc007800d0016107446f86a922da1fbc017802b001e0034005880f100e17143ee859f128d1aa6196834b22a51076007800d001623a420e87ef11de1f7c48989430d5237ac00e8c39100937ae05183610dfa44fa354c0a306c2003c006800b0b8a37ac89486a89bd7003c006800b1e4d1aa647585e50d51244e017802d12261bf435b4913801a002c007841d11de1f7c474834715c6007220ec0a3005600b40dfc35b0611044e0e081bf05e9028e007800b001a244c49780a311ea044c2e2841d22da203a489c00f001a) (ReplayFast.packedGroup 6 0x1b3434c805b23e6333c4e189b70daa263c1b48cab23eb47640fa51f3a3e6333c4e151f38d9a0d7c40f85f513461b4c4db51eb996a47aa8f8c0b1024547be34386c4a3d7216c1f091eb133547b66ce8f9aa3d720a48f589c699f3201c40285c50ba233e27ddc5c71f7547ae3f0807900ee01ec416882f13763e6c3118de8a3d301e403b805b00b20f6420583050646479e0e181f0a3cb0d445fd51e38fd2096a8f0c7f90d0e1b5458a47418ede26fc4328740a3bf1c7c3514bfb8fb62fea8edc9970ff20f9c8ed89bb10b61de44db51dd8ed639aa8edc99700ee01e403d917710563e6a8ecc099012a09640e18256a3af096412b81c303e9475622c84b0a3a71f6440251d187560b5417b51cd8fda47328e7c85d031216b28e6c8050dba26da8e5c6f1131d47263f183af0c6f18dc41f46358fc618d42348588a38f025c04a80590296052405480daa38b0dac40f51c38fc6338a124c6b30d72092438a51c181ba2e22586c33905aa2c3284dc53d213546fe40291bd8dae26da5e9c041069e2f4a8ddc39b10792c361f38b0c9bbb1fb46c94cf9867633e41a98ddd135546e63748e04a36f0c240548bc2a36b069433f51b3818a05028d8c32b047e0c9263fc63b18fd304e60989a2a35f17445e451ad9b5e20128d5c099012e025403c832d028203cc4cb821b067e0cec19a898f133e241c4c951a983fa00228d3c74f0b35469647285609e031f6478051a38baa34126f8c7231be146863f18cdaa33f1de463e519d92be268a8cdc7f51b35466639786a098971f846254c538fce1b9462951978db231da8cac62d18a9356e16a82d71ab6265a6d0cda1136d33de04b809519ed464e0a58149015204228c8cb19134d33de196835519ed36862e886590b4a46443f88ca9100a2c644d987c7134e355424f8da11b01464604d809500f61b3436e918d1345463e069859ca31b13b487584eea317271c86a89be968f026404b8b4696ff0fe41ac8065231205cc0bc8393088620b414b8b7f060946261ac8306a30f0b243dc51858e0e0da440d5183943a3f6c5215181864e37ac192517d8fea216a8bdc01901b145ae184830502fe45aa8bcc30522e70efc1e0806aa2db0c2418286b50d6e05fc294916b850a01aa8b2c6e317ad45861458776a2bb0dd41bb8048a2ab175c6824c538e42314a8a9c5f10b35450e295818300d5160e2c0858282e31874417818f02e2057a8a0c855227f1684358830aa0db41b43534c958fc21ce464a49678fc2259a0d9c86b2252111c0d9806aa25321ac891c2c7088905a6805867d0cfe155c0b48b02a243265c0098011002a24aa880c86905921f02878c7d9107e19e633c841ea1c7262c0098015002223aa689c2d50ffe1fa468950df85aa0cbc18950dd833a041a84fc17f01ad41b63e290e2a07338cc3ff8313062a080c07389dc9c672a147198a3a9fd713846214b23813202541298817049d0e76228839c8017002c5914f65801643c27adc00b213d2e0e0058b829cb7002c8804e4f8016437a5c6c00b171922be00588ae9c8f002c7b2407f801601fa03ec00b00f900ee005803a8103002c040403d801600f2717c00b1eb500fe005803e9c53002c72d476180161d823a2c00b0e892f0e0058e4e96c7002c5e14b1d80162d8a31fc00b0c7d2c1e0058b1c910b002c583406b801601aa3a6c00b0e9900be05e81ad0ce200bc0918feb110a01126e1c49f1b85376e294848a9baf1b648904db58bfa050a631c65510bd2bf613f82ce95f705d40af491b84ee0982217c3c9085e246a499c179089124be414840e921f05f40dc48c5921e0d6449588271052231446789278caa3d2a487c00b104e231403e803d007600fc03f8081105220944878673065623cc32a85c31cca3634474491f83e20c1248dc179060d243e193840e920f0db46ed49018ede23a247dc30706160dd40f848cb8cb219f2398c46f08ce2bea0eac20120da1b120e7c1d5039e2bf2338c1d105b20be21d3c3610651028e073811c803f02f4015400f82060c92006c7071045002e00f800f001a002c1d39141074e007c051800f001a002c2ef85c7120e252c1b59128874f007c007800d0016251c2e28e28803f007c49942fd832e041a016c66119c100ae37682fc803f00ac016892f0146003c006800b003e0da4338402f874e0764179402981ba0caa00fc00f001a002c016892f0ce2243c493801f0ae61fec007800d0016237c398891b0056028c1af836b11de23ac05e81ad186e23c432c802b005e00a42d5868309261554273881709d1007e48789270ff600b4497800f001a002c46f86d50e62246c01580a3128e232c1af88ef1c52075c2fd891f093e007c48191611d8e231200fc00f00160034051802b06d623ac1af88ef005a24bc48088fb003e42ba61dc61f1ab124fe36a849f1c5d248e07d8d4b0b8617dc25849178fd2375a487c00f001a002c46f8923122e1cc448d890f005a24bc3f48c3a921f24fc4874c3b805a375c49749238016003c006893f124623ba49fc00b001e0034015802d125e028c1af86709247003c006800b11be1cc448d802b21ba00b449780a303ae232c1b5916511d6248c05e82f3075630ea465c02d125e003c006800b0ce11cc6016892f0056028c007800d00160d94338cca911e902e61d980b905e500ae016892f0e621f8401590dd001e))) (q (q (ReplayFast.packedGroup 6 0x26cc0f58c971af3034c6b4c3730611325e10f89b3136e1fbc3ec898b0bd646b44c585eb043e26cc0e681eb136e1fbc3ec8d690b2e325c1844d69931617ac10f89b3039a07ac4db87ef0fb2304435b4c13936e1fbc3ec821f136611fc60985a51bbe2f248d34c13843e26cc23f8801039a356c2cd85a1182607ac06986b70e06181a609c21f136611fc6ad85a10b3626ac2e88019136e1fbc3ec805901ae17f46094d5b8c3e0ab2638c1eb18e130e63f28c389a0f07ac66ec36d060924fe2ff845186fe207a156c7d9107507364c781cd055a26da15bc10f0ca219644d58e1d0be2207c6b48b1e855b087c4d986df0dc2270c6fd89a2839b263c0e689c3136e1fbc3ec82ad1326201467c8d5b133d0ab63ec9010839b263c0e689b70be226ac10f89b31bf6268c6bc898b0bd2010424f893f043e26cc6fd89a30be226ac24f87fb0136026437c82ad133e21ac85687bf132e1d9c68342ad843e26cc6fd89a31af2262c087834f035a127c2f4804120c5073610f89b3131e07344db82ad1bca26fa156c21f136637ec4d18d79131617a4020810f0abe4114266845d1b02454c4d541cd931e35e44c5821f136637ec4d1807900ee01ec19682b70df226fc4db8caf133e0dc41b290cb132e038e3fe820305aa157c2f48041046a08cc18b9045099a0ab40e68451093a038a15bc21f136637ec4d1898f1af246bc4df855f056e01ec03c807706e2432c3f28365132e35e48d789bf0ff2096c4cd8cdd0ed620b44dd4cdd843e26cc6fd8cdca3b71dbc63e51af843e26cc04d809900f201ec8d7899f10d61f043df873f0f1946be196898f043e26cc6fd89a3131601040d68af313260d7c4cb821f136637ec4d185e9021e048c09080b101ce38744d54d79843e26cc03c807700f635e42ff90cb235e26fc37c8fdd15e6267a7eec86b1fb946be10f89b31bf6268c2af89b70ede1e4a8cec1c503e1462e058830ca1d717142ee91af231e269a7d3c0fb064d3d5e10783229c87005c06d4dc986e617f40698eee856f1a444cf428b883e108c14582b69b8b17ac6514db1893e1fec3634d0d802e34326b9c5eb195134360e18bc29a03039c677c2d5062d33060208cee875b0eb441e40e3928a022c47f80e301be2bba652c55f0e421e4a265c7ed0f062c5c14891ee843f01ec03c8077194a432c10f89c30fda1f6c768898b0996201469888070b8a17444d38d0d1355132e652821f1386132c4cf869900b61b34375898f06f247d46604ca5843e270c265899f1a02269c6528d5b812e02542e285eb1ae5348e32a882f1f35340610f89c30bba087c65289c2994f0dbc87e4b359052210c59a421f8996267c10f87e10fd2329c4e34b2388ba411249fcfa7137d087e69189a3127e269c08784cb133e1a6404c809700f201dc02d805900f601744db86870da636c46e289ab1b9217fc10f898b1a02005c00c848b0b42033486581f5105a209459183db06ca1132680cdc51356340404c809706e22ebc2254d018bfe371403b8107136e1fd44d5898b00f619d40878099012e01e402d805900ba432c06b85a10916006c22b81f516460d945ea844b02be356c30e87d70af63e6a591c9b700f2265c10d8ea3164634026e4cd230d32132c4cf893f134e36c4087805900ba37242ce8fa9178e035a6e4c0191c853716087805900ba38742f891531f1a2f1c2458db38032035a6d8c4cb133e219c435918a9a4724fc4d3810f0996267c2fd89b71b6226fc86a876f138e219c5a189971a46408c70e9153103a35a42698b329a4726dc2fd8d231b8936c64358e251b6524fe49f89b69a070d24834493f8996267c68189c710ce328449f917c9a0724fc3fa87e70996267c03c807700f643544df886b199e0cb41b8836506f60df48658997131e262c16a8f56999f026404b8cb9089524fe265899f013602643b3876f137e21ac3de87bf0e3e1c148ce44cb813602648ed91eb0ece47cc49f89ab199e132c4db876f0d0e1d048ef44cba3e6476c49f89ab1aa2043c8f584110d3201644c784cb1c3a340c06b89b706be1de43a089bb105a47a2681c07700f6040458f8673136e20ac6e444cb927e26ac8f991eb0d32026c04a805d134e26dc3b789bf0996268c2fa870521ee13b422a848e899747cc8f589b70ef226ec3b789bf23b60c3c49f90691356333c681876701360264020846d12be1c7c26587bd0f76124c408807700f616ec4158672927f476c8f591f31a0643ac4c58db1134648044c791fd134e24fc4db52019b62268c8f991eb0ece476c04d8099136e1dbc34387410da6477e4df89c70e0e1f8465587bb0396477a8fed1f31b62268c875898b035a476c8f58d03021e263c1a780410dda26dc24f90638246418c2654db18b4a47cc8f58db121d6262c0d6865923b647ac8f98d0323fa269a8ffc829138d47f64db8741138e18b433f51fb820e4602875d0eb136d47e632c8ff0a1d7476c8f9836b0fee19642d291eb1a06026c04a807b0ede26fc8fc89a712a6268c300870521ee43ac27651f98b4a025c04a85ff1b6605244d180dd0ab5340e68185a50b9e171c4d189a71b6326dc6d98db09a071714187807900ee01ec83485e9134626dc3b787790e8226fc4dd89c7105a20ac382899b1f36207c2398d02a3e7270c3ed87ed23e626da8fbc26f04e6108a8f9c6d119f1229632e88a4999f) (ReplayFast.packedGroup 6 0xac468489bf1be626ea650c71f1a1237443ca4c8b930e270c4d38c718fba22024c3c21f136601644d18dfb06be269c78580c11356262c0d6898698c7087c4d9810f0fc618b438f8dfe98a3005c0f28bc2930f01e403b807b0cb219fc3168621130e271a5f9c1ad13270d3c02084cf82422fcc1194059996a0162263c32f1a8d016626789c3098e0ac404c809b043e26cc37c87bb0ece01644cf807900ee01ec6cd88591a46266a267c4cf098e0ac402c809b013220044c986cd10de1f024c9c993135601644cf85e718e1264e267880100b2131c158809b013221bc66a87bc899f087c4d984c71b4a270c3f68993099d2efe1f38ba18406437a4c9c21f1366131c6d289c30fda01644cf85e7056201e403b807b0d9a1bd44c790e71742432a267c059133e179c26382b1043e26cc67c880f0fbe0d444c98bef131d131e02c899f136e1fd42638cc7138d131e4db89bf0ede01644cf807900ee01ec26789bb105620b47cd899b04471954628405980b212e410f89b300b601745df82230912131c1588d090d561d8c4dd88672046322c4d544c7977e087c4d9809b0132131c37c886b0f81131e5df807900ee01ec4df84c713761dac26789c710ce32844138c631f35133e391810e898f01ec03c89b70fea26fc3b78077105647b2111c223043e26cc02c847f134e176c5df807900ee01ec263886b10ce26fc4e3855f021e1c8c4dd882b1bc63e6a263cbbf1b4626fc2af821f1366016423f89a70bb611744db86d9098e133c24f89ab1f1a3bb46ea898a9b47087c4d9809b0132368a6d3c2030d1e43ba5dfc9c3177e0ac468489bf13761bbc3b58dde977f270c3f68daf1326369c3ec87dd138e269c1e48c7f10aa21a45df89be9b4f369c4e14de38caa188c33e4bbf904a2efa6efc71f056231dc4df4daf93861f7c6d3c5e7239936062f38ddc9aa31f7c8654059843e26cc02c86b304470ac44df855f1a1226ec38f89b70db226fc08ac7690f25016608a89c300b226ac10f89b3136e1b3437c89bf0e02263c24f87fb0abe173c3b78799044613326a0c0d30b41340e4078b19065a0d441aa89a7133e262c1e490fc99e31f7c7bd411580b21b344db8cf1137e340c08a4d09843e26cc38f87471a8104562af89ab093e1fc42e7880f1a522014266832d134e1f1c3ef8993191e43e408a898a9a0733c440084b90e2a01644d587f10b9e1b3410f8da7136533c602c89ab0b9e1b3410f89b30dfa263c6788997067e203a678c6cd00b226ac4db85cf093e087c4d986fd056233c42e7880e99e3263c4d5821f136601e4196834b13261ae40f282150fe20c9c06e8c818cb216c202cc21f136601644df86f90dfa270c4c782b119020cb41a58355067e264c4c5899701f6333c35c81c32301320602c89bf043e26cc37c86cd1901333e07d835d064d32066e689c2968f005c06b42b1843e26cc38f87511a81038e3f58d2480b316945e48d811386454c4d385db043e26cc4db8701131e1b3404b809500b2038c19682b10ffa080c19b833d133e262c59885f9138e052c31687e30ede02c436287d10b190ac619689b7131e087c4d985a500f2265c8348d51069e12fc4cf81e5042a460468487f50ede0c1c72b8cce81c71b346c089c3043e26cc38085a51792454c02c89a70bb626dc4c7855f01c6265c834835f1aa20104822846908c212fc0e581e5046e08cc8c082b103fa0374640811e897f2f0c8db80172301038e2d28bc922a6269c10f89b3136e1c044c786cd0406038c4c5804119e208cc4cf81cb16621ae44e3871f021d038e10f89b30e02263c4db82030ffa176c3668097012a0ddc2fc814b029202c406e831706321f243e987d505ba0f74363858f133612fc5a38cf1133d01664d389b7131e169425c8097012a01e403b805900f6432c6818daf05aa1ff410180e3062e262c06e85f90286036c2df8019096136be4c7807b00f201dc8658d030fd6176c4cb9069017a30dc02081ad023e267c06e836517aa266c3fa80029a070cc46814d818d9a01e403b807b0bce360486587df193220126c0c5e718e2267c407832d0b4a2f2410f89b3192e269c2cd85f313160d544c781eb0d720c1438f83c91a83043c4e34c978bce1f746ee4c71901e35044d38c9916312e663f6865d17312efe03c807700f626ec6708655130f209c7cd45918df22cea15bc7ed177d043e08791a1134d07361cd8986821f087c4d98591138637ec4d181cd1b02262c2f48701021e26dc64b8e1d13561fec24f85a108fe196415b91d9117a35dc6384c978b22270c0e68c971b03087c4d98d5b8e0224fa64bc1cd0b22270c609805901ae02a463882b7843e26cc380837b06d2267c4cb82b7174931c600b8079039a16444e1821f13661c0404c80951d6e095c2f8821b13562ebc1924c13843e26cc3808099012a31c22c8c9b700f201dc03d87ef192e432c2c88ed11315304632e81168b23304c0e6821f136616440ef88bd018e46ac6ad821f1366304c0e6859103be22f406391ab136e1fbc04b809522ce052a2c8c07b00f201dc64b90cb182626dc0e6821f1366026404a8c11018e22f46c08259049e1c0c10789a3132e179c2c84d818fde1f6410f89b3065a04fc6d7880698230734608832d1ab70d9c4cb8d5b1bc61672608c9b70fde1f640e68099012e02540a582590b8a304264bc1cd043e)) (q (ReplayFast.packedGroup 6 0x87c4d980591346043c4e18dfb134e01ec03c807700b6432c04a8099131602f4045809b05e5043e02e807b00f201dc02d90cb021e269c5e48c211355043e03d807900ee016c86587df0bba043c3e78808821f01ec03c807700b6432c3ef808b05ea026e02e807b00f201dc02d90cb072e266c08791fe8117025403d807900ee016c865821f1366072c35a82b1137e022c3e782ef03a6026c4e141d380ba0264655898b1f7e263a045c095043e26cc02c89a303961adc24289a70d6a34244dd82b1137e1c7c04589c30fda026a045c07b00f201dc02d90cb00ba0ea43f581cb128a022c47f80991956262c4c785df035a02f40e982b3023a048c7398189045a414c348876d0ab1026e03d807900ee016c865821f136601644d181cb0d6e12144d387eb1af5025602e807b00f201dc02d90cb132e1fe4197809513861f7c5fe805d012a270c03d807900ee016c86587df132e0cbc3fc80591346087c4d98b411af902564cb810f138e017402d80591346087c4d98dfb1b4a26fc04d81cb0d6a02544c58601238e0dfc4c782b3136e1b6c6504095843e26cc4cb809b03961adc22e809500f601e403b805b219601644d18dfb134e1fac05e84c70bea2e2c4d544c78216087c4d989970136072c35a805d021e271c02d8411108631ba04dc10f138e01ec03c807700b6432c10f89b300b2268c6fd89a70fd6017426383971052266a04ac21f1366043c4e38da5137e01644d18dfb134e026c04a85c50b8e177c27689ab1316124c78589b706fe263c36d82030e823c52087c10f0e3e261c4d3862d00f601e403b805b2196356402e409980b2268c10f89b3012f0dac060405d80f601e403b805b219601644d1821f1366267c02e89c30dfe025c45e898b0666265c5a6809910ce271a04cc05d1386025c10f89b300b2268c1968098917b025c196821f136601644d1805d0182270a04bc07b00f201dc02d90cb043e26cc02c89a300ba270c6fd89a70fd61bfc4cf88bd06ca0df44cb898b05aa025c4e3810f0e3e1ad40e58d24812f01ec03c807700b6432c02e89c3133e22f41b289970ff2025c10f89b300b2268c6fd89a70fd620a44cd805b04b522f610f89b300b2268c02e89c30dfe267c45e9077138d22f610f89b300b2268c04ccf0b13561bfc6314097843e26cc02c89a300ba270c4cf837b1e1626ac04b90ad137e476c4db409780ba270c4cf837b0131017603d807900ee016c86580591346087c4d987df00ba263c3818097134e2d045e489870b8a26ac15887f1237e26fa04bc21f136601644d1805d131e1c0c4cf85dd117a271c04b89bf237a388a04cc21f136601644d187030132025403c825723b2086a45ec10f0e3e17742c2821f136601644d1870300f601e403b805b2196026c04c88bd065a0d344c591c7136e17dc6948cd7135522f664c8b9a80bb017445e89c7021e1c7c4c389a70bba01ec03c807700b6432c3ef8c991ef5261e02c89a3043e2f944d948bd80ba01ec03c807700b6432c1a5899f00b2268c10f89b3012e26fc37888bd18122d0245ec07b00f201dc02d90cb0696025c4df86f1134e227e2ee880e812f026c04c82b110d21f0202ec07b00f201dc02d90cb06961f7c02c89a3043e26cc37d89bf136e1fbc5fb405b913e261c4e18b31131e016c1a8899e80b7261c4e1889f1662263c1aa898b065a32d410f89b315ba26ac3f8865900b607946478b35134e41d4609405b80ba01644d1821f136622f423c805b130e270c02c89a30d9a2cc44c78add13561fc444f8355131632d404b8da0982701644d186cd130e270c44f8b31131e2b744d587f106aa262c65a8cf7012f17f48c8405b843e26cc02d86b280bb261c4e1889f1662263c1aa898b067e265c1968097012a03cc8d9405b966a261c4e18b31131e2b744d587f1196a087c4d9805b00ba0ac468486b10ec631fc6814b35913e0cb410f89b300b6017418286b507920ac468487629663227c19680591346087c4d98099012a07ac381825895bb261c4e1889f00b2268c19f8355132e262c2fb8d10930f227c196821f136601644d186ff1e1626ac4c3899f1662322a4c3cc13131e227c65a8987066e265a44fc21f136601644d18add133e227c59886ff06e2271c7858c631355227e65a89c3113e2cd44e14c8b98c6271a5e4c5a5179201644d1821f083626ca59acb351915331e1f68bb0991732d44074b3595ba267c645805b00ba0ac46848b350ec5322e10f89b321ce263c36f89b698ff087c4d986b30d6e0ac40f591cb137d2b766638cb519aa271c56e8c7f134d2b766458997198e270c3f98cb515b933566458997198e270c3f98cb51735318e087871f00b2268c10f89b30d66318c24289a6998f322c10f89b300b2268c66389ab19f2030466a4cf993560ddc66ac98b043e26cc02c89a31bf6269c7c18996998f322c4cb807900ee01ec663882722ee3e6a663c21f136601644d186ff013617d46458997136e1ff440c84110132271c087871f10e20f9c6de87ba996b01644d1821f136632d44e18dfb134e171c2ef89ab13160ddc7854c8b80b2268c10f89b31916171465a89c306be25fa65ac5eb21d6262a645c21f136601644d189871386322c2428c7f138e043c38f8cb498ff087c4d98059134612144e18c7f196b227c3594c7f843e26cc02c89a3090a31fc11489ab0fe2) (q (ReplayFast.packedGroup 6 0x49161a5889ea4871f0c1d58b529be717bc6f952418b3e3cbc06b523f857a093a91ed07d13b948ee3918af2a47303dc19452378e4630e291ac6f51b9948ce1c28326a463040c200832aa45f2ff422d522d83be2c6a915c29b0f7948a60bc81b8a44f1bd49134e6b8e4239aa913c5ed193548961618264a447100403b835907fe315c1935221872a2d4a4a5c0150022004c4a5521f89f2154c290845aa43b1bc44fc521b87362d4a90cc18101b1485e12b825504fa0b3a90ac35b179d484e79f880ea4232f0c06c806503e1483e13e82cca41b0d6c864520b83ca0c22904c309060e39b485391f2a40f07b48b586b8a40b12b42e052038ae61fdc3eb5201951e29d454d8a830aea35528b7c29905991dfe3bf916ea3ff0d8c5ea51fd819e0c1a8fac7dd0c5a20fc0318413173d18463138610a3e70f1c1e2806aa3db07e41018ccf145147ae068806a97eb2fd446686010e2147a64358e24a3bf0dac1b48048a3b317c42dd51d58e1617ec8e6c369103d472e1ad916aa38f471c4e8833b1399471e1a98341143d46fe4ef835314ad32ae107803c994b18846554c3f950a0dc45418c3f0ede43545468867104a2a1c40e85fb194a29828dec1df0d6d46e60ee8304a367083c38a51af87760ee403551ad87f20c8a8d5c9f306a2293a8ccc33705be07ec4c35191865a201a8bcc7e10fca28428b9c32d06123df280ed173203a27da8b9c6d10dd627e20d9caa30dd6280202cc0590365450e02c9142a2bb01648ae516b80b245aa8b6c05922f13d9602c916c801701640054f5b80b23d9272dc0591eb52e0e02c8b829c9f016472d4e4780b2393a5c6c059171938a602c8e4680270164009401180b2004200ac05900292d8e02c8e288ec301643b0474580b21d1258ec05916c52c1e02c8b1c8c7f016431f48fd80b22c1a024c0590091012e02c804a80d70164035474d80b21d321dac27307691fbe3f788fca2cf0ea454c515f8d0e1b443504d0b86ce342a8a6c0590c7a18e4035514982f643f28a2c7df068e2b8a882c35d20c7034c8314c5b8d12316a879c28103e943b61b38ffea183016400a90c0a1d71f9405982f6a1a31c944af50c980b207ac87386b70a5245aa6c9c5e11b25430e1f38a58a1671f0c5dc50758fca000a603c33b0fb2301a834c05922e5418e02c90fd0612002c829c28103060f62825c28505060c32818c0cf172b0dbc183495b8b76170c2fb81049013016400a90c28fe317143ec8af90f1e200452a8809150a2e543f8832d06a60d441a3880513ba27e456986ef158207ac53383090bfa02c44ad8a76901317143ec8af914aa171457c87ed1bba202453383530bee2772810cc5515492be63f78af8a00716f47fbc0a90209155e24e8557099934d636a86870fd234d27f9c017165e0d7c0548e6c9f23173c6824f7b8fea21827b7c0590026004400a88ce9e27016424290a90d661adc797852b050601aa772c20321d900361bd886b00193a2e080832a9c0700640834dff8da237ee2ee8bd69917065c6454df78da2284a6f9c4ad0b7537963bc8a149bbf1c244df4dd58682280a3f9c7f315d53746163844c81ff03fc03e4daf9fee1efa6d5c61f107536961bf8eee8a7f14fc8684da384b628126d0d0d5142d36565d28a029afb1b4c6fb4d658422311a086c10d0cfd351e1f688629a4b153403b4d238c5a1a42688c49f1a131de45ee4d03970e281a67cc77923c133de2e48d0499af0d941914cd5893e2f7265bcc55142932d650282dd140532ae2e386530cf9328651f81d713d53266032864e991f29143978a3e991702b40af4c87940e280c4e58a0518ff0ce4637c3df2199318e3728d6498af01640088f5a98971a1c6254c538d0e380a625c6c30daa1b3c4fe4c1392be29aa604c5230c9d2ff629f85190ad92fde2e386cf093e11b46d54be981f216f25e7c21106452f2605e8345197d06f60dd81bd02f2011c0a34b9b83f247ba5c8c059002600540088902968312dc59ac4eb09da14842474b319d16297a56ece531539271e31088fe9387011c12c49bf808e095a4ddc2a500bb016402e491b85d226da346c3490d19173620885cc80070ba4001422b8b0a08aa3c5c7f51b191e2638b8c4a8e531ca448d476d8fea1db2325c789010e1e2a323c64700ce192a4dbc21d04b526ce3728c76839f1f848cc4025804a073a398c0250e6126ae01b90f28b9b1fdc882410d8b9a04324d3c025190d08ae2ef822a934700d4801499f8bc246e24cdc7fb1dc9213e3f5884e932f0d2c8a2450f811e143a4c7c9312041262e3f68858930f1fe45f44967868a315a32bc5cf0cad25163fb90b292871f9478948418fc2210248dc7e91b2923fe3f58ff2917b176c81848b58b9e22d2457c7ff1edd1db63478cb68e831b544b346918fc237a2338c68918a515663bc917c898f172c8a643a98fee2e4217ec7e322bd0bbe3fb8d8280c71f7403142b18fd219c2116c7eb2095087e1b0914883a70a7c7c8410f8a8e475204dc1c51235026605690c8812b13ac2a084ee811701640098011002a23a203dc0590026004400a894280f302b417e407780b22f3a02ec013115d016e53f8fbb1519016602e841100f601e403b805b219601644d1821f1366022c37f87030df6270c7bf89bf1dee26da045c05d00f601e403b805b219602540458347068a270c04c898a8117) (ReplayFast.packedGroup 6 0x101a99ec4df0a421242992d33d054e4b4c70b882724fe0f7422e86cd256e4c941b6830503961a9c6988a74a64b385c1ee845d0d9a1c4c26f842d060a072c992533f8d9a0f7495b92d326721c4c27085bb15763814991533d85360a9c8f9842b0a421ef2955c2a7104e0a6c1ff933d0a424aaa99ec8270922137c955533b80ce01a41ec533989a61154246533794a60eac50851eb83c20a1a2a3c547263a004c150807723d61abc0e45335954e27f451789e11aba2a22999d3330fb21f9450c5333956e1f7c50d531d8342066498e861ca3d720ac8f5533187fe0c74966c871103947ae2a38e0f08ba47ac1ee92cca65f1fa435352cd8396209c36692b92646385c96653299e6a4ca4551532d90ba4cae3f687f914614ca6558872115694c9e8e38806a64b1a9c991ca9b0ab22a72990ca79144629d453d8a7713e21dac8f0531f93e64794527531d9056383a98dc25b204e291a98cc85d10b64a6c3b7929ca62f1f643f18a7ca5a71fd43fc8a2aa4ff49fc55187e714fd2c4e5518ab516262ac28f5d1eb244b06840cc861ca3d7004c03b82a10391151e41792d30a8e138427184d3090a12044158085010e103c20583dd010e021436688270b3a4c0c912866b1f2647ac98b9310a44b167498188270b763e4c8f59225262f1c148f1d31514922a8c8f18a1aa62b45e412d8a3f148243545225225a6261c3a8f5c017041e0d84193922503b647ac08353138d9a1c24988cf93104e4c1479092b70fbe096c2e88a3aa6074ba406a81e100d54c060b9815e8a8f02144178087081e102c96993010d5e121c97488270a8e19ac4159303261f3e4c36686f9261d4c0e3669303261b1bf4984454790560214043840f08161b342a38f93261a4c0c987c701252e4b543f2825b146e28ec52092c514854b5696a8a16a6071c548d9930306c20c9c025812702621672986c6cd0dfa1be4984530b8a961ef2984cf93260e4c169828ab714924c2450d5307959229b42e78a8a8a8f0214043840f0816403c02585472606117e22f91d8a6071c548d98361244b0724912824e8a8f021404386cd0dfa1be4981861d0a8e16ec2e29305156e29249858a1aa60b4c1498387d914314c0e207900f002e057c3c880650b3a09942e281c90642170c2499303260e2adc524930b8fda4c263ef825aa60f1f94982cbd71552451c523530394261db450a5301810a20bc00d801707ba122c033851b02be4b4297fcf9322f2096c5028ca1259d4b565098a0d142a375c50452d380361b3496a86af25a613ec2a385050a920e3424484e125d71bec2dd92eaa5fb29e453d8a7713e229fc52692fb85661da43918794a5f3051c0a4817901b548f65208a55247a284a96cc7ed25b22a2a97bca4514b2285c83e89e0a5eb29ec2b98a88a5e729e43478a76a5df2adc55a8a7f140228cc55587dd22ad4b8e3ec8e62a5a74b5441792d30df24b8c328866b25dd4bc68aa89cea5df0f7496052ed94f2327c53b52d3905e1b3496992e30cd620ac975c82725154ba68f992e786b20c12972ca3b0ae628e296ec01b091246cc96e52e3810a006c00b882b0c3a192c0af80670912134c26f8552a5c3006c00b861d02be019c24492df89c2134c2dd52dd839201a413252d3905e4b5400d86fb0912021400b92d2a5b7280452e913913c94b663f687fb15514b5e3168a74a5ab20bc04283d7002e006c24792d380ce057c1ee92d18c3a194433592c0a59f385c96392cd8fc21a9a965cd3525934b1c70b917925854b1e54e8a8315362994962c49f0ed94b0e3538789142a075c4fd52c19f26217295fc805257b1f643ed8aa2885b10c421687bc98b71f8462d52bb9eda203a95ccab10ab22aaa95bcaaf0ab22aa295ac85b1f8e38147e6cfcd155d4ace3ec8bd6a5632aa458c8a76a55f2ae45578c9f15514ab616592ab90de1ef2954c37523714a5e537929715694a9e6848f931fd14a3e1ba83049a132a9c5568a9f15124a3c7c98d089a6b2a8c5558a011a6a286a952c65915194a8e94e92a1a1aa4a7e32c8a82a53b1964542529b8cb22a2294cca8519062a9294bca8d1562375c555529595124a4e553928f1aa94a465538c9f15594a3e553849f14d5385e70b8a9d0d1e2a6a932cab515622a8c53f872124c94a365588c9f155549e693c8ab2a5172aec9468ab714fe4a2c555528d957649ec946928f23a649e6557927914f94a3e3fd8e60a51b2a9c53d8ab325171fd458c52898fda265a943c65915154a1655e8aa0a5070c14185837301b14a0653a8a7914f631ec53e527f8fc21f8c53a527da4fa171c2e989d4a4fb29c42ef89d6a4f729c45448a8724f318b46f85277944228bc5168e53145535fe50d8a19142e2854505862d1afd49d63f68a310ffe2a2a485c90b11cd49ce0cb80ad021149c6555862715210f6e033806907b549be3f686d123dd49b637d8be49af71fb46bd526b83d60db418652698ed21a3c36b86c28ef708043bd86c4a4cf0ffc22552658fce1a82671cce30b1215d4540451988ea13a428c845aa4c701ac8f991fca4c3149c8f9525f8dfa4322657c6ef195d49762f9918ea4b717cc92880d30b3a149c5b18f5b24b3079c186525781f2315a0b3c1670a1d49563978e9ea4a7288c928c0d322e9493e1eb84e8a49b188c6ac524b9ab2284a924c5ef1e2522ce2e285eb1165491e07d83630651)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d0c55b527b89c2134c23c937d0b7d3e9e912840b05360a8c20386af0d9a4d947d3927aa75729b455493a99ca62aca93dd3330096093c9b4825b1afe28d4523834724f54d96366832d24f62abc52d8a1924762aca93dd3331e1d45669198547244a102c14d82a3054e021c203874f0d5e0f74366936525b245641ae8309018a01fc23c92b724f64e9e3ee87d914fd49ee328880524f64dbe7498a38a2b3489420582a325b2101c32886af07ba1b349b7832d22b23d845245159a5b2456495b5371893e38b29b2c407199e4d7c43787bd26ca4dbe8db8326a6cb101c1ee86cd065a0c741ad936509c2134c2df53659e7e4dba919d2250816021c707854705360a8415182a7080e1d3c35783dd0c3a209c98092330b3a11fc243937100fe02b40ac832700d60cb414383d516c20d749b24001800224129b2c5c50d9a4d949b7c80f26dd4e96521872314894dbe52d89ff156644e44f15225810a383c9125233880e1d3c2a383dd0816021c1518e0f0c3a4c049198019015a0c9c9b793a50dfe2cbc98753a5865a1abc36693a506164cec24486fb25154e967c99333100e4ada9b7c5c309a612c29b4c7ed24f148ce20580871c1e1874980829b05461abc03f817102be115423c817506164da498783dd26664adc9cd930108160a8c20386cd0dfa0134919931d0b8a050e0a1831d029548ce9b79232a6d3101c1ee85bb0b86171418e80fb0096093c9b486f9268f4d1c9d1d39f149229fc50d87eb04b54e7e9c79075148628dc5208e5314894e3e50b8a131412394c50a53798fea2aaa9b4c6cd26d54c769a788048e9f20bc3a750ef94023c7e10190ee8e9f209c78f931d0a8e4de43a7938f081e4da49c792fea7330f74996538fa7324c749c7865108ba0f74366939f10b94e8612d9391a2f24e42650cca114094e7e3e187f715062a345438f351e994e3e1ff938f27114e661ff931d07ba4e649cd539d815246029cdcf9326314e669c284e10be21c329cbca43147e291c63d8a44a72b4ccc12d537ba6f618726f2cde514254e4e5508aaf14da2a2c6888aa8a71b0d64736474fa63a1d3c207936925ff19441ee92d310b91d3e9bc8f1f263a151c1ee845d0d9a0ffc3a78651271a13842cb938f0cea15442a1842d26b21c1c43587bd084e0c1c97f535d8ef2218a97fd2ff26ba4e4655187e914354e3e2e283ff0cd617c42f980111722488c86590e321820d346f3538d8ca24e24960538b90d62d0a9c4c66b270f00540088e2e8e9f4c743a787050e0e21ac6c58deb168618742cb93708e9f4c741ee86cd270e4b6495b92bd27121d3c2ce5389a602187470784571b1602040669312a70f0ffc36693850b8a4d3c1ee92bf256d4e162de85bb2707315c9bfc101095e00fa9bccf1f263a151c205840726d24de404388710cea4dfc38687110be24e061b4881ca6ff134c23b8b3326fb040403f537ba60216729bcd31d08164da414d82a7010e101c1ee92b8a6eb295c3bc8a54a57319449af867526ca1ef443787050e0e2ef42df80fb26ea4ae29bbca3f17c2294a9bac85d26e71fd44fc8a4114aa24344ee531d810a4c729b4cf1f07ba021c04182a31c1e1874980859d26d24dcc1ff8e0f0c3a4c042ce93751c3a399498c537589c21c329b9c4e12602101c38693719c3a17fc40b832726df02b4083536d948e30e450c53699e3e020c980859d05360a9c04393690b8a0f74366935f0f7a10b4408842b060e4dae9998bd7256d4da678f80832602167414d82a7010e4d929b3cab10ef22aaa9b2d35f0f7a2044437536386e60c1a9afc4df0a4215aa0f9c1f3050d4d6e40292b114fa29b467d8a8aa5a3004400e52ab84062bfa78fc82f1e3d2b465688a31065e296a568cac315a149ee70385e114c13c7e41392ab267a4ce41eb854724f6066430d932509c23c7c2a992d10e0a192a968c61b03324c04968864a9e3f00540088f1f091d4b462dd840b081e0f74384931306b2482293dd2ab07ae151c1ee861d0342103c205935b06ca49ec385918125a2315a93dd2ab07ae18740d0840b081e151c9ad8651267a0f7422e86cd091a124400a80690cd615449af936124f621729b0caa315621a24932527b8fee49ea9afc36524fe1b3443587070f7a07c4213830526bb3e4c12d92ff14914d6e0d0865107ba4d6c00a801110fe23d29adc6510cd64d6696c885ca6af21a43de53558fce1f74550534f8fda1fd4554530181564c029a3c7f524794cc616e85731c9549e693c8ab6a557020c1ee882725564d1c99883ff25a62ea4969933907ae1174366861d264a13842dd885d26464d3670b92652536435494e5331880e4ce4413845d269a13843859331269d4d4e79a883ca663020c043933126a316fc33a534f8d9a16ec7c98e1710e249945e59314a69b209c20382a301060f5c388932506d21874193934b8106021c99893498b6a19d29a3d2ab104e0a8c153829b0106021c99e83d70a8e0f7438287070f7a1244992886b102601a499d861d080e0c9c0f886510cea0c1407d885d26231f3c3fa8a7713f22a6c509868d13b94aae99c92ab0e1a13849885345a1aa2aca988c3dd256e1fb45d492b70fda16ec98c52ab81060f7495b87ed25562ea498853438fda34c453f5311a6720f5c366861d264a138438485bb26214d0653f8e0715194c96246849100323c7a955d2ab264a) (ReplayFast.packedGroup 6 0x101c0f9c8711795050e21681430266149c7fd92650b2616ec31d914d0c3e0f74245801b273609a43838deb1f2637a4163886b103a2f1c21281f29bd3102c203819d165e361e9c8825b148628fc6f48a48885b04cc2938ffb24ca164c2dd83dd2736499481e84df0266149c7fd85930b761b3431d8143229a16643848d87256a47cc8fd840f010a1e342168306a3f7149c1ee91faa56b4b6421a51fba62647cc8c44d87a5b20f744378d86a07b04cc2938ffb24ca164c2dd92b49b0f36f43de827d04fe0b141858435a68a096c5218a3f1492291c65087250d12361a0a1c1330a4e3fec932863d0b2616ec31d914d0b32187c0438083054e0a6c9af84350032006c23b92b5028640f49948711252e20ec8bc81e722b540f6435903c8287101c0dd81430e2221c49c041438e0e1ef40268813028647ea95acf9307ba1b3498392b4886b04cc932808726be149c7fd85930b76453431d845d0916138c21a87051f260f7498c4435854e020c36693ab080e385c96c86cd07ba2af481e842d256e4c8c21a91931e4638129d5d2d905360a9c1ff886f0f7a385c55e53a9810e103a9cfca4914662974555897b14012af69949345258220143508abca6e317445465345a57a2a843f08ab6a5832a8455b81cf156549964139264a4f7219c7c652658266149c248845d24f649fc30f86cd24ca19441ee9370a4f71174099852707ae4ce499e8c4109221384271927f0c3e1b3493d92c124cb1c1470b933f24c94b062dd861f25822a8c53f8a8d156e15cc2e58e34a58349fc99f83dd0d9a1c24960876725b2216a960c01b0aa600540c9819d24fe0f7495b883b25821004216932302921c947b68a7900c62a1a960c40723020cb44a7527b8266149c248845d24fe187c3668e1725821c1493d52c18266149c24884e1267216ec7c986cd258229fc5468e07156d4b06099927f0c3e4b0499fd32910754b060998527054e0a6c248933d0e121ef443783ff267d49ee994883b0d422a8a099c82b02654896834830a9a871f7c3ed8a108e9f2a8455b93451551186e514834113b504ce41781328ae34b4c49588f3003a237c95588e88a8f1ff49554133904e186c912874f0d5e151c2b8847f090a121c099927b081e021c03f84b11a864b0433a937d9c3a17c405485bea5834764987527b87fe4cc498785f127124e12099c74f0ae2186c1ee927b25824cac5d48132a46f291c5579237156d3d065eb85c51e82031c2ce41338e9e1abc30d8571090e151c23f922524f64b04207807f1a864ccc24280871c1e0a6c15186cd26f618742e2813326fa4a5a960c3dd258219449b8d34f10b94b063578487266212141ee86cd25824c269a79318a5834ccc8078f3f26fa4ea293dc74f0ae2121423f861b244a1abc2a383dd0d9a1bf4960840f010e01fc258927b2611350e8f98d42a613489420780871c1e4dec30e8597015a456c2e19308a5834d3c1ee8ba925814cc61ac800b06094b063a786fd0ae2121430d92250d5e1b34960923326114bfe5578a6d15522a2c65dc68f1975474e53489fb154a2a1c9b889de8ae3186c3a786af0ae2474c38086ff25fe4cc29bfcab114662aac7ed8a009d8720fc3168a791d8629ea998d225081e021c5de8e0f0c3a4c048ad937f27324b4c9985399a73229fc3f58a1aa7331f943f18a0aa6634e649988a0ca73338840018a4325ca28747258a40a66328145018a1514164cc4509537f8b8616ec2fc8098a65b4cac98d52b1955e4eac55b527b8ca24cb28e9c74f0c3615c48e986512731474e912840f010e383c14d82a30d5e1874980915b24f64ec4099c6af23a61c0c5de85c30b7602640998131049d474e366871509a6474a93dc6cd0df61bf45de91d3261122c64588a8aa30729048c189eaa3a74cac2dd85c5260915c630d83ff244a1d3c357854723a61be438086ff042a4eb42b8927b261e0d945978305097e0c24215812b1f6949ee1ff866b1722488c04587f5273d15c638086f90c960d9437f86af0c3a4c04184930f0c3a49ec9bf9181191616dc03385710aa5474e30d92250e9e1abc2a383dd0d9a4ac49d992d923a64ccc6ec92b6936f291c4db89fea3a74b649118359060a15442a1842708562aec3de927923a62c6453f53b387fe1b34335938900222e44860930d8b8a4aca958c61b244a1d3c357923325624c349d8c6cd25154c3636686fb26194ebe524800314354ac63a786af244a186c2a3923325824b7c36692b0a75b146c22b8488a5634d3c95853a995562adc55a8a1b13ca0d345da537da69e20149be537f8b7a4dfc2dd537d948e2abc91bcab3246e28629b2ca410ede2912958d333269616f42e29365100a4ac455793a914d94d2e07d81010076182422a85baa5831d3c35792250c3648cc36686fb0dfa4b029a4cc8b0c394b069a793050b8a352c79f527b98ae2ef42e15233a5d20d6428d830926021872719ca251c6627ca8e1d1f306153e9e2e3862d2385186e4139233244a102c043854705360a843a786af1f4e11fc243807f24f6167430d9349015d49ee06680cb07aa0a1c0354fa7a4661944912840b0e9e0f747d386f90e021bfc93d92c0a68f28ec83a8a0ca4f70a8c20383dd10e24d2c83c8b2f268d456683e89e49f4f48cc32883dd26b245642a3922508160a6c1538087080e1d3c366935f10de1ef493d8fa726cb)) (q (ReplayFast.packedGroup 6 0x10d64138434a79f275c2ea89d2a6374d144035273865a201c9f5489f8cd619b42df8f2d18ae21dc7174435913e19449a2813108ba1b34309927309c2138c26984df0e124d3c21a8e0527ce4c6c5eb8807231e2aec196848f268616fc03392af024a3d543528395279e4b5c41f53cfa7ca1e2419f89faa55f201c196865102960c1c883843f0876302c3de4e05a69e4d149e793e6886b4d3c3098435160a4ad48c7835d15760c8c0fc92ae886b4d3c30993451c0a12042ce84351e4619ac33685bf0202396c01d8877065a201c52393eb2606096a21ad34f086a4f8c95f93ea9c0b4d3c22e8e051e464ff455093db156d4ff67918ab89c0b4d3c32893450cd619b42df81011cb600ec43b885d1c0a46449fdc9e30bbe29f2702d34f086a0d649f58e0524dd49ce30993450d9a122c24680670e264d3c9fc866b096249cc9f38bd7100e171479f832d0b3a463c2df812507b61a94561cac315a2280a939c6cd27f246c48769272a7f34c1c9e352739e7e4f1c2da861324e616729e3d2bf272549ce335866d096216fc0808e5b242a035a7ccc5e7146d3d0652483ed146531060a58ea91f32051a44fc89f268a1b347a085271fd631042cc8ffb278e16ec95a91f3194e0c1c791835924e53d0644f81311e814d665378aab16922a32939cbd727cd3d069a286cd24e63d049ac84e10e124b7c9f392b5231e3c8c5eb53599e82362c245861d00ce322c9ac53f794922aac5588a330ef22bda9acd34508ba1b349ac93f5189b2a845578c4d156d4fd62e28bd6a7cb4f945145359a68a1b342de93071cc6291c5458a310cb20fb49ac53e5945a3dac7a64f41a4e61b349f28f4109c21c24240859d256a4f8e5b793dda606033401d52738d9a123c24683d700ce1c2496f861d19164d3c55d843516de2ae49f3526f947e0f845294f419b16122c30e806727c5227e9a286cd1e824b6493793f509c2138c38493e724564ad499393dd231e117424783d7113e4cec30e832d238e49cc18380c502e205229fad26f1e821b349a293f3a60e398c9f3526f826249bc9e380670a36149c9f7c61d191646c2937cf4125b21b34098871309c24fac95a926f0a4e310488293eea7e329241f08a5ca4df4fac96c926f231e4fbe79192bea7db1de46cd53eb948e296c1f092b6a7d3290c1f08a56a4df117424783d700ce1874645832b064a07e4196889f15462aac55b8ab10ef249ba7a0c6cd268a04c496f8d8b0916123403385270c3a322c2e193e5096202140af8f4127cf291c51883ed256d4f9696f848b00ce362c293861d27c7322c8d88712a7c3075c50d53df802e07c29eec61f27b948ae55b8a0114660cfc91553dda68a39229edc789257e2aba44fd2d9113e1e249e653d99c0e2a0a44fcaaf113e29e2724d1fb107e1a447244131905e04c29ebc85b27ab4f543b7876b15494f56553877915594f4e1b88306a7a31be4382848aa79f3db440352c195422abc34492c0a79b29d45418e0715414f2e2f38a20a79328a419a8a10a78f1bf4384848aa78b2acc6418a8aa0bf417c54153c38ab24a729dfd3bf156d4aae9a78aaf13fe2aa455992ab14614f065168723145d4efe55789ff15522acc97d8a5a99d31da467453bd900a49e2098c82b02614ec650e89eb140a290451d8d5d139d3fae2c98feaa7534ccc99653a598fa28ea9a5ca4717be2862099c33f0fdd04c60998613026132de3e687f514ee277447f8a1296334ecc402431d94c22a1c5428e53151109a655d880f24f1050e65b93a5107504c60a186af0266149c30f82690032006c22a847908fe209c18e81310e024dac58c4d879472000c5054b19a7461fd49bc8a77154e37c45524131904e1abc293861f07ba1b349b58715163216ec2e1934b033a101c98e8105081e01dc09883790536093a58cd34f27324adc6c38b19196f2f7c65b8a16a6974d2c2e1536b8636193a984c30b060a0d7406c431d84d204cc413814308fe1abc29383dd0dfa1be418e52eb817a162a6c3ca39146e4ec42e48a3a963329fc5378a8d0b922c6218ec64f063a0c6e0c08183061509a60a186af0266149c30f92eb090a16642c9863b0636361c1348407263a456c25885bb261d09a635783dd04d240849848aab21662ad2984c7e5142e42cc50950218e02408412d8a43149231545225021a6f21fd48108aa684d34cc41344d878c76164c2cc84850d5e0f7436687151b0e4c7425885bb26114c7604293a89b0f06fc6c38d4b2611361e91b93330c2f3cfc98e431b82664bac31d859902861abc1ee86cd0dfa1be418e831b22b6101a18dc3dd0c760c74293933106350c769a7933304b6290c5208a470ef22c5a18dd34f0c7612142c9859907ba361c2dd9307256e4dac8a6863b06120c2c18d831d04f220140e486170fb202bc4814d87896202142a08d86a7774ccc9dcc805246d4ede51d80e7139d49ae8f9926aa5d7050c35781330a4e1b346218feb071a134c97553b5a762096c9d9c7df0fba282a9d8cb1914714eae16e8e4aa703451450d535f86ba0c220a1c82b02854c6612d931514914c4e1d0839b140d499634381cea4572aac55b87ef140147ee51f903d970e294a0a1c1330c26050a6f4d1f30619361e205886f085b0a9c91541438266499431d85930b32149c7fd861f0b7610b40a187050e163e4c6c3826906e210968f9830684d3) (ReplayFast.packedGroup 6 0x974415815b260a04c43578cdd0df61bf49708487269e4ba49f98a47155e2aa49f68a5aa7e71b3412e8cdd0df61bf498281310d5e056c970848725d24d3c92e8f3f100a203c3ec8a5d06a228029dfca431562295c4fd890d13bd4b869a786cd262e1224970866b09624efc12d8a47279f27ac8088a04a77f019c9dd835d06b2182499d85bf02024c229ddcfff097d4b862448067275a4b8430e8c8b0b860cac258808704294c1612e8cdd269e1bf437d882b0d5e1b349ad8487260e4c149f593b9a60e4d3c40287c70fb22aac5468a6f0cb2468a845c32302520caa2ecd3cf2116176453053a9946e0f84525535b84ba33749a786fb0d9a4c5c983932d100a4a1a996d307262e4d6a97fc91b1431491642e8d7f9afe4fa272dc05d18ae0ca26bfc77925b933760ad882b04ba04c436692ff265649149dd8d7f090e396c4368cdd26664ea491b8807100a0cb42e28f3f0b3a034403582c30896049461392bb8b7a484e2a684b099bb396c24386af19ba1b349098a4727722aba909d25d1e7e4aea72dd32b0d9a484c9998e5b246d484e9ea9213287e291a909d25d238e484a6bfd3bb248a4cac35786cd262e4eb42448067277e4cb443692b127e60f6c6bf824d03720de422282bd27ea19ac403833522414fd630e8c8b27ea16f2996c48900ce4c5c99586cd265a4fce95693ad0c3a4c0464585bd06120dbc30453bfa62e4cac35786cd26764ac472d919106094eee92286cd284933768f98cdca7732acc62e8a30a55b19447a8cf51288a290a859c7d9156a2aac7a090b2a48b4cac35786cd090a1c0c98b92ab255a4914403832d060a3df2956d2ad26564b7c9d2c6511e9d4bfe415825d02624bfc9d28715269e1b348d880fb282e4ccc79f93b8a74b1abc36684e109a61214381848325be227c98b934f065a4eec97493a4a7774d3c98b93bea5ff20ac12e86af02621b3496c92ff27e6512c2439411266232ac2ce85c52775512e9d6848900ce4f5496c885927df19449f75449948a000c50b54478ca218729f9d2ff0e2902b6056803aa77b4c5c96c86cd260e4ef297fc82b04ba4ab636684852515056e415825d02621b340428e0f04d2056c37d86fd09622dac95692ff188b4c1c9f38c4527e54bfe0428e0f090e4d3c37e82690d5e04c4366832b03f24bfc99893332887096c5218c9f14814bfe0428e0f04d204c4192832d0df61b34983880f27d54ab60428e0f04d212c45b59317091214849f98269255a4d3c9838b6f276a4bfaa18ca490c5a28e2956c08300d202143c692aca5bb29041f08a5482b720ac0428e0f04d2097409886cd02b6121496e84b123622daca12d3e728624a5aa08d34f25df4f5461e4269833e09a296ec82b026209740ad84850e2937661f38a34988b1f644078a01067e28ca0adc0851c1e1b340ad870309624a2c33685c304d3065c30e415b8e2a09a499580851c1e020c35786cd090608649778dd910da49140ad866d25b9063e960885882b71874622815b031e01ac03e844904ea072296ecabb25c649e26ecd32b0d9a5094a088dd884d3021470780830d5e1b34a2192dd00fa056c07e861d064a19b41968268a88b338452254438d9a1384269928b0cda16ea9d2c25b100e291a982d2e9260930f661e8d9b274951061f390f0849b1a941268448a87f2bdc5184dd9a62e3762a1ec03b007a0e9a832d06514b150ee1ad8304a48b1b34242870309064c5c8f98d8704b626dc4f59245140950e65428b0913b950de58489de84df1e6413787929b8f29546e389f8a86b28eca19d42717bd50c698392e291330eac51a417582ea2262a17c347171d50b651d8a25149e0f7c719542b9442341451553bf900e4efaa14ca7714e23e4452f493382fe24ca98bd317274e2adaa13c62d14e1509652389ff1552296c4bd8a3084bb209c12e541ba836288aa11c2dd146150863f482f6a83f02a401d541d8fb629d2a0dc3df149931ee5148a2d146231ec517425d90560972a09c36d06114e5e19a834d13994ce67a58a2ea58349cc3b78a2f1e962912939ca411e9628aa72dcac3100d076e0ed824e921700445c8808b0026242a6dacab5151a3a945554c479b6a051c1bc81ba957b29145ef8a16886b1cbc61c425d886a04c422e86cd282609742938feb25823fec3f68e1727aa2af4743885887af079c182425d87ae1174366870d09c2134c240859d267216ec599866d0cd6501c0548e5b041a311c7fb80d100d6076c12e81c8988f4d3c9a2889f188e49ca99cd39b272e0fb41f09339195628ac7a09419945243545174caba362311c0548caaa67329549378a5d2503435452c43d7891a1384247806726720f5c22e9280a82b4f5442c5281a69e4d1436694152502506444f8abb277950669a2832d06c23c3c9f55417a3620d6c191823b041e00f405481bea5034a049a78d3127cd505636685bb0c3a4e6c93c939719160fb48d88a251c02288aa09c4350e1d504633692de886b20ac21a540f95421fa450c540d946a0f9c50e51eb81aa03348f9806b23d601f2a05d34f268a096c52389eb14922814a04c34b129d501e2df80a91c5d50160438674a80747848904c3d987a293aa00d301061538865468aab1a0a29ba65ace2119694ffe1018a30a7fb2a1c9f48b9ea7cb4b6455d92bf27cd084e19283230076084c62b53e387da288a9edcabb1571))) (q (q (ReplayFast.packedGroup 6 0x1c441ba8f1b187e165c40885ff2826091c2258feb9ece3a0c30e4c3f8e221b342ce918f1056505c99392d31a1230fc32c8f509e374cec43883070b2e2072269c1f302b604c427084d30e163c6c7f5939126323e4c96992df06ca227a7f5cf1b063a12040ad870b03e60dc48f98ea91fd616648a6830d03c2464603f808100fa242a7f5cf1b063a12048f9815b06e21384098859d231e0354035830504ee09f422191eb03713c6e0ad870b09c207cc4388feb27224c649bc87f5103a290454d89f91e36284a7f5c15b03e61c2c270887117964cfc22e86cd1eaa3fac8c8533f95562a8c55a8a0114661dbc8f051919eaa4b4c94e929b23224c8686a8a3e9fd7194496f4b1390563e4c42e926f27e24b7486a8d08891b0fb488443d5a83e460218ec1f302b61174366927f091a1c14385831d26321f2c9bc87f5154e073c54d431d82b607cc246870b0e0a138424781310d9a1174034927f07aa2c4c18e4f1594520fb49914b1386e249fc22e90d723ce0c141ca882b26a64d821ead27f10e22f2c18ec82b26fe4c84589933e83e7209c0ad87010df21abc18e848703e63fac2cc83d51e2950965248aab279f2ad48218a32a77317a4822538fa0ea285c5099043140540863b786c89e2b1be430f86ff0d9a20ac309930f23b2124c81087c30f8a4f546f486c3155537a63f2938e996f1dbc5fc43d58d9a0f541b88de887ab21c45e592d310560e3430991d909264f5414389eb148228741018f14850f4f5473441f3863a056c37f86f9026207cc143882b07aa16749dc9233196e4bbc06892ed0ca24d6e9ea935aa5df1e44977861ca7731bfc1b2930f064a3cb47ff8cb702061e4430e866b04254d6e9698858a5f7279c58a8a02850f07cc18e815b0e021be4366882b07aa0a1c9bf92d325f641d4935ca1313ce281c4bd8a0287ab1bfc2f8930e850f056c37c8701063a07cc35786ff090e20ac1ea81310d9a16741438791246632dc30e865124d64de49a4cfe9156949ae97d926b0fea2a9c5528a552476284a97dc9eb1482291451a92fb148549ae12d87e5211a216265bc10f0c324762143c0d1018e0dac845806b007a21dc0e3828683e70c74243815b0d5e07cc1b891f30609152619e910883e70c740ad86f90d5e07cc2a4882b196e1bfc2ce918f01aa49ac993d2ed25df19b43358ff7096216fa935c6f90719383e52b8a2d154a25ec4fd454982b61abc37c86ff063a07cc087882b1c1e15248ec838c996f165c40b8308871b4b4c97741f386be0c242cb81f2863b056c37f87010df21abc098838d18864eb4033806910560c741ed8cb724d61bfc38086f906ca0c8c192916f1916110c30e930f1ffe3d9a65bc6ff0e021be465b926ba5a64e8a65bc6ff196e205c1928c8b0c3a16d49874cb78df21bfc380804d24664bb433681bb2746353c3fa8ac3196d48ce37f930e863b01a403386ff275a310c38086f90d5e1b349938371060a0c2418e92d324d6204491980c50272112c16682970532072403f526ba5a649ac95692eda69216f2935d2d3009a49ac919c0d901564ab430e431d86e24eec25f90d7246607e494b92ed0ae60c72993c06726760934185830501560d7c30e93058ca23d52935c371119a10fc8c98269029148ce7c98f0d246619446148fe92529499654d89f914aa245c5094f1b865a3c6a8c8d191238727f452c896f145d464693290b393ee294c4bd8a2885a32f7c509428785a20a1a7f7ca5507be28aa589ce170c5a2c4a614cfef14c2176c5384ac384ba29da18fd427151909e63168ab484bb18b4555424d86160c141bb80d882b7209c9a7815b1fd6149c30f825d0d5e1b3412686fb0dfa310c2cc914d1586291c55489ff18524ccc8e18a5b07c242cc185830904f20c7c4b78a30863f184c2de8101063e072447a50b3973e2a2a614cab704b6470c8b94ac395864ccc3ec91c3140229bc6148a5c95874ee431e934f1586470c12d930495874d3c561934f23220c22458ca49151a297432c8be0849b4d3c0ad8feb0a4e187c12e86af0262117436690b3148e2aa4559876f264e310c38a8a6d0c7a16648a6855f11620934999926b037e39a2126c86d0e2a2adc523861f170e296c1618c67049922c6536930711614c9e5548ab30ede2adc523934f0d5e12143819317136e2e1c52d92e9287d42ce9a7815b1fd6149c30f825d0d5e04c4366935b18861c5431e8599229a21b48599327058649ac999824d072a20fc6e58a6e849b0934222837903723d9c042864109621702993d32726661f640df8aab156a29745378a330bce0cec5da5327a69e4c9c561c805100e3cfc1968ac301f6352c8838144a64f4d3c0df8d69264d42ce9a79307100a4ccc0df90b2a6b71abc36684850e064c5c9ad934f18894d6e293936aa62720fc9898a0525c3356451a4899a62622645025173970e296a813c9eb148229148ab8a1c99bb27cc70389f082b7209c0ad4c4584b64f3a405c76f1b35185e5f0906510b1056e12e86cd1056337437d86fd25c2056c9fa937f0fb231149a7902724ba185a0add2e104ba337437e86fb02b620ac35786cd26b64fd498b93ad0912019c9a794110ca218749808c8b0b7a45cc4055411a4e636344fd813314594fd655789ff15524fce7ed8a30a5c3097466e934f0dfa1bec970933304b6291c982ca3713d628142f38cf0a5c3) (ReplayFast.packedGroup 6 0x4c422e86cd2596021c04192ed0cea4da4a284f67a6523d9c55a53698d5e11e4380931b267a0d7c9dd533da5a63d4298dc70125df4e8c9cc8feb0fea4a8269ace171a694bb6328845d0d9a11fca2852cb8ca23444964c66b0cda0052961ca49151a4ae63fb825aa41329fc5008aa30d1a2792894c62d14453d9e5588a6f28ca2a8a69ac6a1258d34467c994148f43209c3d0491fa3e60dc4894891e8f434ec422b882b105e137c3828707009a1be4328801b003204c422e86cd1a221e8493f849100ce01a499d910703e209349658feb1a6a49146a793729a6b49fc69a47a182624ec400c801b08ae137c415882f1a221c1c38286f908ba1b343d085ff0be23d0c5898b8925951e8626f81312762006400d8457105620bc68887070e0a1be4328845508ba1b347aa92091796463c86b8b890f421ecc10a8269010e4ae47b393f0a4134e4496585bf1fd603ec7b34feb94924de412d4f67a6e64912688c7070e0a1be422e86cd10d63fac99e8491255e205c6888325064609a42da94050429344640b85c500d207c493f86cd25a64dfc7b39209178602c42fc8b8ba5863c54688878917162a1a961ca430f1228fa7b3c06707b64b2422385f91ecd4abe93f8b43178e4b4c9bf825b148628dc5208a3f21a228e27f5c6cd1fd617fc2f888170b2e3e4c7a18e6d064a3d069c88f409fd720745a1837125a620ac9c8825b230534d636693231c2e4b0c69a4d119a2229e2270ca7524062a0a26fd3b10d9a137c415882709c23fac23c847725be4bba7f5c70d104e20ac22a86cd08fe4c5c9b493bd1cc716ec2e28fea98f347cc622830b060a05541b780d889c34ec426f8827105620bc098845d0d9a138437d847508ee4b7c3848abb28164c6c73144e188ae20ac417801908aa31e42704e63a68a4bb45238ab7155e2a8452d8e058e4a46ea270c6cd104e4d1430e8171269e1c4c270826916d646c49838e63272513869a7934515f64c04992859d0b8a38142e185f3020a13847b1c2c906c2110a702c5c5269e4f1a63cc457104e006c415882f0c3a115400c86cd0d5e11fc37e93170d4a31140418269042a2dac195930717ae4fd2622cafb28011a969a7931704b6291c7cc93b489c320149f544df904e137c4158651269e505226fc82b105e19449d88c79269e4914366845d10563114384940b08ee11d426f84e309c2115400d813123e64c6c2df86a51c0a2c149c681791ecd3816a05934f268a19447028f63024a06dc957531ba69e385c9f292b103964ba263cd3b1105e20ac622813118f219449a7924498f34c6c63c53ff867e288a63cc6cd0ca24d3c3898c79288e19b400a8d651ec64afc698932d8bce297a98dc6cd08ba20ac328845500364d3c38982c9265a19ac33680151aca3d8c98d832d257e171479f859d0b7e463c093812528ce43cca2b824f066a07e45168c9f14554cb69a793f8988b194436686af08fe11f437e934f248a4d3c98b8c45148e2abc55489ff04b6327c97493fe988b4d3c98b941125d2311263cd34f265931365118c7913a91a9635293450d9a313419687ed2635519e366934f0e260b24221832d06c24c6c7b15245a48a2162a32c76b1365518e50581d713e1518642e945319c2509aa2fca3107ce296aa2eca53174a28a2a2dc1d718b5516610882a89a2329c452f8d1114ed515e5088a1b0f122852567cacf06760cfc4f654558a8615443de545394ae2e945165451a7aa21649bc87f5154a1e2454d544f85961ef2a26c20d0551512e4fc877913f5511e328866b2659511651683e714ad46a68d4888ea8870cc463c425f84be072294cd299154d392e16a8e4aa87f3a9455653e1a7c22802a13d0c3145d505e52a83e71455504e13c8a7aa79b50ac51253b1905e0c729becfdb14654c8e5148a5307ce4c8a9b0c3b7194d4d4e529872514ad04fe185813f06094c9e3168a78a5df2aec93c92eda5b24afa967c5dd1e014ac69e6927f0d4d4a9e5578a5723ca27ea67cca8513e62a1c67c8a24a54729dc4f88a7919f2288a950caa714ee2a9412e8df0a117288c3f18a329fd72014958431d904e0c72655d26f2645227e54f8a8319062a72269c269020d0c760ad831d03e604c422e86cd09a61c1438393d11b16019c293889f07b632ac40885ff0be2205c7a28feb088d3d164158f9327222c4c12d83231482416c5214caba7221674655886b16863ea496992ef1e83096c9d84cab8b3a32ac976866b0ca212c42df937d01ae03ec7aa4cab90564e446558f1ba5924dfa655cf93105632ac84581f9288532ae06b8791002e02a430e832b042a30fe0438f44913f1c149e880690e0e1174366889f10d60dc440e85970bfe17c418481cb23ce435c41592cf149228045198f41151a27942a4c2dd0a91227e293806900ce362c99d889f0b2e205c183489fa1fe16740668c3f25da19b433584b10b7e04141af889e987f20ac61f8bcb16273e4c5894c3f9f2620ac409830523ce435c589cc3d27fa3d543bc929c89a7056c18e81f302621b342698d8b0916019c2938c3f07b62c4c65585f110563422655c71106f61b342ce882b1956342497792ed0cda19ac48584b1057a16fc09284429a134a5c68492a3254d2c4e36688711e3617c44158b13252e47ae94e92a125353c6e38886cd0b3a20741b4837f25de1e44a238b12987f362c24580670a4e)) (q (ReplayFast.packedGroup 6 0x4d3c366933327a22c6440285c51592166c309900f1e7d23ae3aa8827105e4dec9a786cd277a1c5447593a70fb2511a475d37b104e20bc3aa882b277a0924366934f1fc60d64731871511d645341149411100923ae1248827105e1d5441593bd0d9a4d3c9bd8fe306b21c5495a88ea99bb34c453c48eba69e20142e28807105620bc4138fe311d60d5469e941091d7171466e89f10b7616f46a585e511d534f62dd85bd1a9623ae255810118a223aa3aac249104e20ac9bd934f0d9a1bf437d875526664e9c69e83591cc645342cd85a10b8a034c8b947558df61bf4124882710564dec9a786cd0eaa34f41ac8e63204d469e9118324a04f20142e292df0b360a1a731c069240d0c7619181f90ca220ac64f86c9063a124c54385bb1ffe18223aac827105e4d3c366937320210926413882f10564dec9a782490eaa4f5481381eb0d72398c869d1cb267650ea813c82b27aa209c417937b0d9a1c5481390d3274e1f64a2893f125b5434e41391a728a24f944f68a5d21a627429f2c80727270d441a989c8a34f469c6988a4ca34f201c1a88d3113e1409e5228d9b14b13f8e9bf87d9204d1d56124882726f61b3437e86fb234e1ae43aa876126364c5c7f151a7904e20bc41581ed234e1f649bacaab24a74e4c55851a7a69e3f8c8a691a69fc720ac9a78fe324a64dd2806ca410ef2290a7f1d00d1b3629347f18a4aa4a7201c40283511ed14036413882f149228d44f58a3706a2403269ed25326fd0926413882f10564d3c36693331a7a1bf438193d527a24f94124871f1b36281c61c8a5c84931c0c37e937b0d72092411d832307ba4da269ec82726664d3c3668d3ca8d703342d054578452515aa34ca4515ee28ba731ce691cc52c661438b18a8cf0f742ac496f93f628b44b78a56a8cb0f842ac5457a50e5052a23d44728a317f456c544793ca17ac8b94e4783d6391c35c541d81e600eaa08c5c515762b64791540b8d5a1d248b55401819e0c32099c9fd02662a9a813d027100a201c2e28f6d15b25002a02d3c1067e27f439189faa8034f5457b8d311445364e51b8d9314892b1e4028af714422b1c2f689cca7f3170c26b85bc9b27364c51c53e5948229147cc8af8a7a3201440385e72797282419a8a20a78f282c19a8a22a77b4ccc9a7825b289229044f58a0506962b8a9ddc3ed067e36e298dc0d526354ed605989a2a7630d2c1aa89caa7274fc42ac5253a566253c7b68ac7067e3da2563ca21158e1784929537b8d5604c29b9d34f2666253c402937306963da29b9d3331b454dae42e8859284e1dbca0b5369a7aa2c5a7e8c651269e3f44559535594de4d363168a5ea65b29bc24f8a8ca63745342d052dfa29a0a1a95ac65128294046500901114354ac60fc8afea5170dbc93150c1802243028b9c805101e1f64500835513c93c6e2cd85a101a6181a703c783112d326644b88bf0571193e1438804892301a464c42878bba4cb20f9c3510fdd056e554876d155d04c6413813082ab29dc7038a84826305540ad81310a4e07cc248864f25be3c6c22e86cd10560a1a327c15b03e649fc09885270922055430f86cd10564b7c9a7864f0e9e4ca441d93408c9f056c098852703e61244384882b1c2e4d3c0aa92df105e1174366864f256a4ac40e5831a8d4b296c1d58a1883e7209c35281310a4e056c78d882f03e611e4357882b0c9e0c6c98d46a5904e1a92731ca43148228d46398a1c8d4b20bc0f9847908aa056c0aa86cd10561a94945934f262e398a352c15b105e07cc23c86af02621b3437e852726d61a927a2c9f3150a2a1c51282031c813d068b98a469a13157c52f4b1393e2080c511431d9c821b2424f8a6882b7056c098863b02aa149c3668b131e8a3fec8ec882b105e0c7423b8d089627056c098863b0b32164c0aa85270c3e1be438393d11ff6006c8ec882b105e3d049a68e6d06be2c4a7a0cf9310d62d0c7d48d671e814d369c893131fd54c9634786c682b704c42c981550a4e056c7a28ffb0b754bb62f38a68a5971c9452952af807e00ec2e0415ba69e04c431d86cd1e8a20ac417815b08ee4fe27a2c47f27613c6e37c870509213b6e53d8a170fd6512263cc9fd154e28bc622c20325212dae55a87e1153d2bee3fd8eda8f43387c50587e71421137e22488130885115e51b89ef14ce28844b78a4a87b7299c2f08a76849b3da419f93ca82eb4d54a0e8a7c82ab184c098c13108ba1b349d8845708aa137c41588270f421874417815502ea09341ed92df050f0a1c68843db88ba1b34992826916d61c448d8935b050f4d3494f424d88aa115c00c86af08f211f498d8c4518f209a45b58b89252e34447c9828725364a745218e53146d05d60aa84550d9a11fc23b91d91a11055622b801b105e187400c817108aa117436686f90e0a1c1c0ba93250922020c0aa826900d208545b581f106560f6c99d824d1e350f6e36686f90e0a1c1c7c9886b07b60dc418480b115f52e2e5248a8d146629fc16e920295f730a493f8b8b26fd0f6e36683db088e205c9574791a412286a0bac70708ae006c417861d003205c422a91d908f605d43c8808304d208541958b12923f17fc8c747918e0e1be430e86cd02be4c0457d937b00ca23ec40b8f4482eb1c1c37c886b1f52247c3c8859d102e05d4223844b04fe01aa3d0c82f0f4219449d8882b09be) (q (ReplayFast.packedGroup 6 0x4d14386870f269e1b346e292b5116648fa96dc5eb13c94b3e2f589dc91674d3c124811d0e1e1c349a2874f0fe2371495a86cd0bee22cc50d8807066a28cc6a580fb0cd619b410f8b909167435450992bf100e0cd451588b301f619ac336821f01154ad650b92b51da2278295ac6cd0bee011c4038335145e352c07d8d0f032a19ac2df821f002212ac930c013007d48fe95a90d524c13716366923f1b8a4b3c930d26113b94b3e36690d5256b2794930c5eb257d37165538dc513c148fe95a9095a4a246c49308ca695d7083491f493b8112093a3f8c11d04921d3c9a2870d0e1e4d3c36692cf0fe22a7c54d8a530ede262c94f85ef257e201c8a28aeb1e660cb4508909514511fc6366893b154e2aac52a92bf100e1fc457585eb0ba20cb41a38a2b13ba2a1484a8a12927724ec55a8a5d270224ec52e86cd257e201c57585c50bd617441968a3325b6279249dc6cd21aa296449d90d50d9a4afc4038dc515d617142e8832d13c228bc96dd1ed212b034c0239094a59f047412492b78e9e4d3c95b52b5a56a4b3a95bd2b7259f2a9c54d8aab259e29da95bd2b5153e34a453a52b58d9a34c493c493b9276285a405cab514ba202c52452ab82f205ec18352a7939e27445c389e4a4f329ec86a8a7ea3db2a2486a8a8ca39721a442a844d036e2c728d8c5fd231d46768258130a0930684824518b999a2a2a863c75907962152813c1cb1651404600b80d89fc70db40f3824e9f4b2f84527411d904e04726dbc3611eae3cb4a1e48ab94760b5c506422b8cb229820adc63b0b3504769a7815b10560474115431d9b1a29a208ec82b02b6047438486cd269e092418e86cd269e092442c877925da4afa448c61f229a09ac24f811710b221747a5914f0f062244455900b0cfe03b40d48fc498b73e94502464f812602344d4849f099906366db8c5a82b7092408e8709269e1b343278aa1156e20ac5578fe314322abc3948aa90ef21a1c53689c1130224f40ad8c9f10b614e4148818d112e1a741d98c9511153f8e5548779269e20bc5238d9b14b60db464f885b15ee07e41ee83231461381e23687889b9718c439c883a9a7b1e0c8f7829110b5201632e865f1e72316c4458e0710b5193e1249345023a1c249a786cd0c9e372c532464f8c9e20ac1249345269e092470b811d11ea1b3440286510e1234f49838f3f201e4f427e8c5c50b350efe1df83d69b6f1cec1d1883c8c9f09249a2811d0e124d3c366864e9b27072c8c54d3d8b8a2b6479f4d2d818a35a258cca410ccf2e1c52a431d94ce179c95f4155869e2db208ec82702aa0924389934f105608ac08e86cd04562abc554831d250d08ae5548d8d155d047653e824915422adc557872513fe2aa438986cd023a296c1158d37143108ae5548aaf1fb628c41ac8c9f1b6e156208ecaa904922a84557877923c228c49a28ab70e82194434389c1127a4d3c366866715164fe406e80fb08de08ac0ad877b0ab2278c86381ad069e02ec08e466795522a845579345156e1d0434389c1130224f43338669256e0fa4576869d075e2c620aac82b02a933762f589889917023c04884209013004440445318a621b0a62dcf391f89238e4718560963311bc58043ad8e760eb2563c359095a12ac9118f2d0425265e32e865f15da2c0431983af107d0806100878323dd1d5628b86a08c6f00dc01a86c68b4f0ecc31b415584921c4c9a786cd0eaa169c0aa8a9d19ba27ec36692a7100e0cb41aa89df28a2265c87e48f58d9a11746968130911b09dc8ce446f88de1ce435045a78492209c95e41558eaa0924389934f0b4e27e454d888d0d9a4794403885d14aa0cb419f835507ba28ac4ee8fff158e0552446c6cd0ca2201440385c5067e0d5451589dd1a964a722d3c249269e1b343bc88f5111a21644138651257e17143b684930b4e16ec4f9488d900e209c6c692bf0ca20d5464f876d0442169c62d8a8d26fe22349a148f5904e09244fb87550e264d3c3668aa311ea253c1a8835514a6276c563cca728a2265e8f98529026123d653a88f506aa276c64f91ed27b123d64a78aa28eab209c124934f0d9a4d1480882490e261b343aa8ac7269e23d49a7877916320c743b692bf10b2169c4f9899714190c763bc876d10b2124c328831c963327dca048a108eab4d3c3aa8a9d142a265c4fd4ac793f6502450a4755a69e1d5447ac9f91426265c54d4755a69e4f6c3bc876d1572216424985c51d0d0c762f785ba8493209c417882b26f64d3c366824915522adc5578a470ef20c743aa8703255641d450c8d9b14b60d647319279229a515a475c0dd064d1d8e255803e8eab209c124882b063a20bc9bd8715246e3f440f586b927ce0d6ca1d81bf21a6472c73183c72286147c30e8c8b260210048d8431d905e0924523882710564dec36686fd27ea1d543b183591cc60c747b8914d28d616840358e2901a607948c088f5191613f47ea861d0b72134a18ec6cd1056209c124882f148e1bf437d93f50eaa1d8c1ac8aa9155e4d3c3bc885910b60f7418e4763905620bc9f5475593fe4d3c99992fe8493209c417882b26f64d3c36682490eaa23ac3818b1906da07ac73186b906120c143b1914302fe147c563882f10564da4a0a83dd27dd2b1e9ea8ac70b3617149598a4915ee28ca563d3d5269e4c5c5638d92963323ac381882726f6) (ReplayFast.packedGroup 6 0x21c40f39330a35346a49634da992f628ca625c01325a1304e08e8c130e021b344158da926fe20ac6d48ab10d1e224455a876f26f20474609870118964dec366835f21464fe462881ed2302040448186c309264bd44054da99056047460986ff112236a46f84e0f892651a46a68e0f148537c69ea94691be24f54a348e5314862bdc5164da9912220ac08e8c130dfe40f46d48df194be29a49a68df09b531b34448811d18261c04415835f18964f543fa90a318a24604080803b27f207b49bd8da90f8a1f8c51c8d9b149a1b0c24992f49b53224408e8c130dfe1c04415835f189640f48518c512302040401d93f903da4dec72990a30d9a290c4fd8a7925be277c5c385db1f2e010452b8da925eb0d7c2dd845b1022140427e922300d647cc9558446a07b2914556893912fa26f453d87e31009312e415811d18261bfc44892971056047460986ff1122312a6b0cd612301375e62891809897312c6eb903ca56331f45304dd7a7aa375c3f18c7d14e14a4e9588b2e9baf375c62a503d9f2650fc5434c4b98522a2497a929b2525304e448811d1826312c385882b1ecd312e6098aa311222ad481e876f26f2047438885f50b76124c62553f986be51da609d03d023a22448e98c13153e1fd43b793f90e1629944158adca7f3224408e8711105617d49fc8f150b76366c0818ac714a54d66a0f8e6c9827224408e93590e1620ac99490d5182649e29acc89110561b349ac90d5155a27f49becfdb145d4d66448882b023a1b348d4503d912240f4990ca8d0ff62ad495280f0a5ff004497f4c858396321281ec891023a1b348e9882b2079474e9908a44a07b227c81e91a9a1aa51e4556503da1aa4a6c99c489190562242288d2651481133624f8041069234dc1199057073e133428891a89883034c1bb85ff188115261f685489b2711b45948d930b1d39260e1803c9c0b28fc96b903c9b1b28ec51c9475146d084e91182129a4750c49894cd58d0e2ca245ac33d1761224608e86f9112221ac702811d112221ac9ba88910f4a04c408e886b10221be49be859b0c3e22d261ed3fd0ef230f245ace070fc23922448c11d0df21c1c38286cd1a46224452089f915362a945338aab0e4a335494e92730fc21c9466a8a850b9e26d44ba89311f6e277402088b5201651ea66ac5f1103a335461c8a1299ab0cb41b888cd14aa43144ee48919a46047437c8e170e0a1b344488ab126f24d9c9ac91d912df124c3b648918d9a047438286f90e0e348c6c687f512de08ac66a8a43126a25e44dc8a870b9e196408b88912742247c54385cf137225e449a87e123a611aca3dc18d173d3356366811d0e0a1be43838d2312de3354115c7f504560c7266ac7790d9a047438286f90e0e348c6c68e1712de3354a3d547d9f6e4cc431c861d09a6057c0cc8b8899ab1de43fa93a128f233547a2547b8fea2d2451d5479993e15640fc83dd21ad25be3fa85f123b2124c3b68a4327422f2c6b3896e9b1b28fc3fa8f1527422f2c2f892c69a47047437c8d8d15362a9453b8d23155536366c6937d24a551de85184bea6fb047437c9209a4fe48fa703ca9d24de15626c6c11d0df2385c38387050d9a36345248ab114fe29bc2ed8e07254a409e67d8a8c9c0f28049be8aa314de29fc1b28f8d204e286c16b92089b1b047437c927f0e0e1b34a3b8e07125a25c44d88a9d147e20168d0872b23421cb43fa88051b19381e366811d0df21c1c93f870528ee381c6918a689c0f1b3408e86f90e0e49fc3828d3528ee385c3fa85a51c0e290c4fd825b178e0dc42fc9067227628b4813d027097d44ee1f6913aa8ef28e453c89f1288e1fd412d83711fb6327c86d8a229a6b51cc69a8a6914ca4d343484d35985234d4541929f19f534d62368d35150e51d632c89529a6b49fc3928d34a8e729c4a238c7ca8e328e4a238d9a92df25bc521546f803204129f1d3e3147151b63bc8a86a8af1de453454478ef229e2702ca4115362a945558a550fc23812005c00b07ad2c465888bd8a87b0cc450c518ba5b2462aa08c1ed0d7150265268a0701c627429fad1c3154d4fbe4b78aa4a7d706b44ef53e783d606fa9f2ca850ed22a2255cc6cd1e1d1d563f68ab88a27144c3aa53db83ce50ea9aaca59072e285a6ebd41326aa0c7c5618dd725bd391e1b68e46a7b3064c0ce8148a3f747ec41d883f191e1cbc1cd8a58884b0db421253d1954e2a6c5618d6aa77b0b0c22153418fda4d029c0ca7704ba2c629b9c62d14ed4da651c8b131762288a99dcae914614c6e4da864f13414bfe009801511cd4bb695a8a64a5bf4c9c55852b5953629d467d8a82a4c3290451d8a3725ca341291fce4928624b5c99387252376348c526504b80ca4c6a46ac0f500750476413811c9113222446a4d318bd6272a4c5ca05069a273a459c29f038e086a13fc28104fe093a403ca55068e284a3f8c56d09cd1c366a58ccf1ffe19ac33680768493412c8a6411d823a09243a788b3153e2a6c3b7870d253e262a386c24911661fc408e874f268a1c34387934f0d9a34c495f88070b8a3ccc9e480471a1e03ec6a581b50b7e087c335801500224982698c24911661fc408e874f0e1a4d3c36692bf1a623ccc84a8a7491670474124874f269e1b3445992bf233a17448f6519d8ba22a126e2d1b101a651448ce914c916704743f882490e9e))))) (q (q (q (ReplayFast.packedGroup 6 0x2aac55a8a6f26f23fac55886d927ee39040fc825708660c8a0a1c00b10365264435882b1d8618b49cc81429d87002ca4c881b10d64e6451c8a0b074220ac76154999162002c40f85f929320e3465ed3991979526651c8a77149a20ac752c3e10ab229e2458cf93116236d44588ea529320c7c54487e31056315454354999162524a752cf9314ee3a94538549783d650ea778c1e51ec922c600588b116763bc2a4ac5270d653bc645884d31de242b47c98db5292a50d450654959162134c77890ad292720aca4554918866095aa45d3d518f94b068cf89de9d4b3a9453d50a3840633ba778cef110562aac9cc8ab10d1e2e2a778cef12582428c51d52c1a732522c77890a38cb24b0463e4da58c023692731ca85151227cc36d8e629de320ac77890a2a91f30045114ef19de2523651d919f1485522e18f8c6514193bc626988b11cca4e64778825aa91307ac1ba8f6499771b8465d546986fe208a61ec9670672272a458cc3d151a2aac3fd88b0987b30f4a28ca7715861f8c58c543f83d635a2a09c37f103530f67c9882b18794fd659c8a389a474e6469153d1a22a27429b4c37701814c3e1bf80c0a5ef293486689d4a06f0d7c40d4e5d9426277453389f9003f0d2400f4e0fa15e2f640e590369b73127c72e4967865e0ccc4e84791948229dc52a8a1312ce2772269d27f0f22134c0cc920924fe06646dc8a4914ba4fc47078c132702286a707c35f06ea4cfa6dcd27f0332474c6dc8c1306d20dfc97b90d5261d36e6196927f06be0dd49698db926d106661b8837b06ca0662269c79124fe134c9e88aaa89a7134c7078f9289a7134c707c79124fe002c40f85f51c1d134e3c893f509a631f454153f5a3da19644159414a4f349e453a5381a0fa0dfc4f24db98c5a2e1c7a98a1f1b7227b265ec62d26252ce65388cbd14991e463c8927f167248269c08aaa96731e44415920924a50a06140806a8f2349fc005886b27ea2ce41bd836506fa4b4c96a8cb5287e2064a0985c50bea1e443169468a87f504c93f943f0c5a514259cc00b1671521e055817301b12c3e3ea8b0ea90b006c0fa496785ae259a681cd0314352c3e5878306a2b329749f89158a90720ac52154819466280489d89e4a6d3506c9b4510da21a2792a3fc5cd143d51f65c38a4c8ccf29043338aaaa8f72874a3bcb7d146951d65109475144951ae29585230f8151a69d091a9147d50fea1f8a8ca8a3504c9d092e5140a23fc4e7543f996a2a8c3438ccca8274e8451c53f580162cea9e7c6e113ed4e8e5268ceb13a14d369fa8a44a66328443908a148017209c00553198202460297bd42725ed4c3e5298a3f142242244ed53039426277452a92dd20f94b5612d8a40a40f18047da51a9a352096c7b38a3913d628dc4e7846d0d1a1f5471a4e1f947e284470f8002a3bb366451b51a98fd21f9c50550a3948228ac6008a849cc31c848ee400b823a46a40058aab14824b549bd8701240e284c3f280031cc24b4c85185f1163e04049205207a5aa047400591a926f62244520882b27aa31f457b8a851456454c1af8639240e453296ac00b155622445538a9b0e5e047436692d50e1620ac53392f5a7aa31da96ac00b15562a6c3f08891154e1cbc08e91a90e2220ac2fd875f026236ac2cd51c1955629045618bdea35322440058aa710562a9455587232097468453b4f4587ba4702731ce651e89057e19883491399002e08e815f0e021bfc9bd800b11221b34731904b0be22c7c8a9859f0c3e20ac054924121464dfc6f4cde90285412e005811d02be1c0437f88910fea20ac9d14edb8fea3b6a7b3d1471409398e08e815f0dfe002c415930e82bf04740af8e63163e17c40059391112220ac3af93290262166c2cf861f01524904851883b279e2922731c11d00162244731870b27223e4c98c4e639122398c55a8aa314de370c5464e639122474c005882b265230e496a415f9122002c9c8811d02be1c2c707c82b16932d24a098f6721aa4b5a609c7f527223b6c9d791d321aa41d45084b49a65220ec7b346158546086a2b8c76f1569134e3b78a9e871b29244f28a5d14364fc483e4199a5a64c620afc00b272222443fa931880170474609800b26f6412c38086ff09a62244366882b071a51ac2cd88171022398c03585710c3a06640af83d9010a0c142b790a68ae3147c35c81e509fa15c20ccc1710c3a057c0418199059a112a1c6c6cd09a6047400587011122304c9bd882b25a645347318371071a4f5470791d88017047430a83750e16134c60988910d9a4b4c415875f02622d242f89153103a18e48a6800b10e12d2670b92c727aa08ac5a491ec8fe300fc04087f08c2b304c08e88910e2217ec26986cd10561d7c098859b0b3e033465583710c7232ac8f9914d1c2e4b4c30a830503c246448d4845a995732ac9ea933f21aa51a28d4c49327aa1b0a269cc13023a0d7c8d4937b0e02412c731914d00d6454ca35859b102217fc97a83d9060a07948c0803b09fa134a97ac35f1cc645342cd85ff28d6454c825806b25ea079435c851f28f94bd61af918125a2041a8d4c11d182622441af882b0ebe04c48d485fb23aa51442cd859f17963aa431c8871260646049688107158e4762968c08308024a5e10a90d6a35320ac3af81310d9a1c448d492d1252d46a68d492d18be2454c5e58639229a) (ReplayFast.packedGroup 6 0x32ac61f8e551d432e24691c0dd1f7532ae9828142863f050c328855d27ea3e4c18f8fa5028630fc72a8f9319562e2406e85731f2619442e385ac9a0727b42a38a1e863f15749fa8827063d32ae3288c5a863f0c7c7c981430ca221c4681910d1a460ddc750860110461bfc4158caa9d5b0dd47564d8593b62c24514431f8286209c61f8e551f26194468193d11712037402d8b8901ba0d7c7c987e3063e15cc6c28c290b5936162b980dd0e0a361440f53d18ca2399a691cf53210a1f8c691831ea21b49f49e88a8d221a28ca9e8d27d0fc64f4418f85731612287c8948b869a07286c9cc862d1a0536a652e8da914014fd652681430ca229c43fd8be08abb1574554949b0aba291c53e82d70fd6462a73fc37b1cfd470638394689a47254c6914e459e962892691cbe114952cc6529900513b515762ae8b31104e47043478827290650d43e58d230f8a1a1c72294a30ca241cc75ed439156939161748e450e0a3af2722c65105d2391437c8ebd9c22096a722cc2925d93846435837b05923bec33a81a11d79348e1748e11104e348c5244e118d1e209c9fa882b20e62ac23dfc7bf1c8a1ee2598cb3114ee2a147088a409d8729547c98be0966315743288b311d863e4ca5294a781e22a22a52cec3294a476c52254a5a94a38462b987eb1f263842a52cf931d86528e32894a181e229ea761cf93104e19447618a3b25ca28e4a1885c711fe273c930948f86fa18048b84ec385d2209c761943505ae0ba49cc9202a86b50d45464ec3a73221ac538948f230a096a749c011002a3b0a598cf930aba2cc4749882714913a4e2ae8e930ca2185a750c601008e1c2c7b98675033e065475051598ed222c27b0c011002a004c4784ec38026251a749c55d16623a4c52488251d853a4e2ae8e930fd62cc432882e904b645646668f60a2b31fac174915904b621948c28f54a8270e5c16b9005122e2722749cb31104e29fa666c8650e0e504a598c83316621f9418f8ccd1d251496292856c863f20cc18f8b87149d3a4e3288e92999b0b5c3f28ccca93f0b0c0f48772a93b120c035549b8d1e52664158aae8abb050c53e855d148d2f8e2b48be28e671ccc0ec8b268abb41cc2ae402f8fd600ba0c6c7e10319311e0238c46a633005c98c53898cda4e22818c3c7206108063fa82008a8f1b6c2a34b738fda2dca92dc37324b518462ba861096ff0f045bf44cd8dda1332017c345005d05a67d18168a8a33e4c9eb538fa5a64e3a949c7f52525311e2fe8c469bff1f9c6ff50e58dd64392a1cc7f701e110f61ac843c961f1f24587480b8fea202a3f8c0390fe1084e1ac82129933024464c51738fda45ca98fc7ed263d30363f68c0c9217005448553f98fda000a265c6d1099541b63f4906ca2cb1f6c8b24b0d8ffe2c32792d1791e4921863fa8860a00b1fac80243ad8fc20eb2100c6d5040111be3f0846e8b4f1f942d34f898fce3e2295fc7ed257d1dee347877a9dcb1ff47724bc98bbe2f22875c2db21d53c063f68f00933f1fb44cf45cd870e1732386c35d0e193f8e1618fe2a7ef1f746bd51e58b9e3bfa8afc7db22bd3f0e3fc8fc297f71fb45fd51438fda4792768c7ed1da133c63f68cf098bf1fb462f4ae18fda2b8261ec4111879431e43490c69acb0ffc6b24ad185d22b424e1c3591855176640085d8850b0a148a142059602222c576820510e91dce1bc89c28847023c0488422840b1dcc10286c4a7df2be452c538195f2285a430c3e90f0621820a1c827028545f63b7917ca5c34ea45258a0920fa274a950d29b17c140f65538aa51162299a428c8511dbe3d6a76dd43914553b0ea468a409d4b04ac8c04df1990629e24d9ca57149622c639089b2902b1f0477c856a89a7280c83e89cc828722c4005814309a60d941b8837b27324b4c96a8815103216ec43584931db6096c3b78a1d13d6080c58ac6db0d9120560a184d306ca22c41bd83710bea199e415939925a64b5412d8a43146e403450e89eb0d1e1b8458a44d38286199c1af882b27ee002c269866702860d7c41588151d86514240acea51469199e9cc81431be220543334df1801620ac45888190bf232f61c684338f2232f42198a388ccf199c5248a5d14363fac9f893808ccf050c4589399241216f406e866706d232467b387f50006348a598d43125c1199e9698cbd147229345058c911445050e45884d30016207c785881b0bf2012c0a18ef10cce21ac4158b3115562ad4537937915621b646f8843d25264fe498c85b7007607b49f78e978d663a5c22d4df193264dfa598c00b1036199c435882b254220ac45884d30016206c333886b02863bc440f85f91e16012c6f8843d27f2460498c81ed007640f459887e30c5a20ec38f86b327df4eb423e91f300d60c1c0b981810c3910f60f5943b087a09626f8c81b10d63c2c6f85375a6ea1b8436c89fca6eb29ac36d89ee93273bc40f5825904aa0af410d466790564dd400584d31162207c2fc8f0b028620ac2e28667148228d44e78a37035a3a9486493f913d6072c37089929d4b290c5208a1d100b0f9c2ac466790563a9431687e30cce002c26988b1103e17e40a1882b1d4a43249df862d0fc62e1c48c899d12ba2012761c7f529124fbc7a985589d4b28e453b84339d4a29320a1c8b109a6002c40d881f0bf23c2c0259399293221ac41593d50286)) (q (ReplayFast.packedGroup 6 0x52d441781430cda19ac219882b042617d48f4831d104e49e448593290ebe49fc0cc8e81103e1b3409888f129a64c641ff804910ee4644255922f09cd0c7621994b5042647a441781430ca253aa109c82b296a20bc0a186510866084c4358827295a3e3430c866723522cec366948125a640f493988ef29e253b418e90d1148644ec4fd48ef9e2a28fa333c43304261864a5a886b1f1a52b441781430cda19ac1b28b43169a4c640bd85b50d9a4b247b080131d26202404592ff299e335447746198866084ca568827105e42b42c88666842720ac109882715b9084e417882b028619449ad8433104e20aca5a882f028619b4335836529224c649778213299e16d42dc881f0c324dec22d549186ca3adc77687010bf216d4025821f1cb60174a4854eb9e160d940c754819556520452451a9a5a649fc96a825b286228fca7391a89b43284c50d8da11421063e969818e82f70b041ff817a9edf3dbc8a3808a91e3336c9bf48e991e2237c47988e929f624aaa6bc93512f226e4581492d925a25c44d88b02a9ab00fc01d85c2a74b072c77952a78666038a91fc21b04ad482615f8da98422095a65ec62d19fa4a9a648cda9149110ce21992d3105e4e940a14b4995562a8c34394ee88672d242198827296a20bc0a1866d0cd61944648882b197a49fc90487f5248932f61af86f91de2207c2da918099231c1c5ab85b529a910ce41781430ca210cc7aa47918e0e532a219c82f169252d421987a110561e44648923f1fd532463838cbc8f2320ac219882f028619445a494b510ca53ac83c9311248910cea5a882f16921be44139399105632f47f58433012e32443c84433905e4e647f594b5009a10cc2fc94d6997b532c65e52a3a54629d2a7fcaab143629745008bbf146553f61018986a9f31f043db829d059553165558a0114de4d9ca7c8a32a9335264a6254fb8ef21a3ca7cc6e1226153de16a868c99ab075c66a54f58e4a2852a79c10318ad3a4671781051d2120165558a5d1466201455854f1945228847b5895ea9df1b4c59454ed93a6277c86889daa9d721948c254e9a9ca505c42e54e7a9ce297c2ef89d2a9cf176c2f489d4a9cb1e2ca2954e38ec21acaa70cd591405537e27684eb0a4215b2a6ec37717e1376618a8fc31bb1536e38594cb86fe2fc25a4c82f028619445a494b8a5c329344ea8339144545f638083750f95375e9708a3698270f848be4b49905e52d441388711692375c2fa8bcb27323faca6587911fca304aa65c5f501f60daca6b85bf09b6208a6ebcb49104e20bc0a18651296a536c2fc85b510562b74a65835f1bad536e5a4804d104e21c441781430ca252d45e594d71056532a5a4c82710e252d474a8b4910562b72a69c5f501f60dac5f894d709b616faa67d4d3165d532ea658a4d140e1faca6754cba9a2532aa6cca371c1227aaa6bc70d01f60dac98c92f8a9ab2d84a69c077171153463fa9414a99f28d48a38a54a99b0da474754cba5ba2774509907d148152969ba8aa713f21bcc533503d94ee529453c4adda4fe2b7274ac3691d112d261b48e9495bb2b745a493d5207953260d6834f27130104090402f8bbe00ba5e7c66b0cda004c9c4440388062f3aa63caa71cd627e2a62caa523c227eaa61c32f066e279a4d9ca591366294a998d331142d31d61978c74a98328a45168721145d52fe52a89ed1fb6295aa5ec5f529771c2c40c54b9a5a64daa60bc0fb182d52de01d803d064d52d6400882f063d05ee225844502f606e2a59c5c719a552c63828b3aa95f21ac3828b4ca95b21ac3838b80958749e42e3927f1586334aa55c6d5226152a65168c83145d52965898c9e99af0fe466b54a39a42299aa4dc37d01814a3e0f5928ea9331e0ca3ac99717493b8e3eb858905c20b7c7715469a6ce51a2a39c6d528f133a636d8ce895bb2a7c54d8aa315ba2992a34caab154628048f08a32a4f349e453b54378ea639c2a1ac54713e1506603281ed11f94fd63809488a7a341a48b6830703da033c03548218dfe2082982c37710410abe1f182af08412226022888908e1357e6af86b2a50329a437089faa3db1be424a510d93e20d0c5118b13216f0b544c341ab8356409e319867e9f4b06a433f47338d9e1cca228c6010e1611427a2c36b1d871804382881e9cef1e2c5584e458f162a72708d1ed15053636a0c8a3299eb0cdc4c34b8ba502294a18fc31f15162aa48cf949895d31c0c86447cb83d63bc43c4c25904aa0a6410d455d892639da18fc55d0286194418f87890f962ba45c58a77150a3eec9398f4510b92e2e5c5855d063e1e2457486871b1a33d4856882b1c2d36362c88a3e99eb157418f878915d21a1c2c88a83180228a2574c78914261a3c85b4789828619445748a8524e6524c4138aab14ee21ac8568b4d15361b343828a6708da1e2467a4ae99c222ba45c5c1431f261944a4994a695d3050c4358ae91b1a2e2c3828b4d143934d626e86b2971728ec51c85c725ca19446c6948f1612273a574c86b104e050c3288ec315d242b45a68b430d9a1c142e2882b1a6a409c5374ae98286194472288270b2249fc5c58ec30fc615cc7c98b3b0e0a2ba4a3a4ec3905651ca708c1430ca2281450687fb1c2203c450b4e11904e4e6412d87071c2132aea1b8a2c863f050c328831f1d86290218fc1430aba0c7c51d8a051472) (ReplayFast.packedGroup 6 0x12a42a095a909de005c0798c2b0f12086c0f3825700d60b2424095b2896f3074ad58379008e0af43b9825703ba084425b80f5095616e4a6a4b35983a0de402380d3018a033c0928b35283e56bc27584a90956315c0848c1b857a36a259ac01b03ba3bc460d80132b5212b459a55afa83e11d48f9806b058656baaddc56309d156d63668709212f4afc5598a7d156e425c5504c1d808e0de409595b90bee17f43008c1d2b6a0c341e495b2ab734f9c3818992ab6b0de4300812b0bfa17dc60e81eb185656ca60ec12f06f2011c16487091bbe1dcc0e195af23e607740f585f70bfa04ac30095b5007656e423a8c1d2b6556e609595b786f230aa60ec0470e1215a460e84e8ab6b07ac2fb85fd025618041bc804701e630acad987090ad230740ee81eb09d214a461595b305921eec12b82a5043556ce5608abd24f238043a755b19d82188454c55afab5a095c2218321043556b60438083057a095c03b8442ab570de40238eef09da13ac0db85211b4b47cc92c806a983b0de40238da501ea12b425580f90076307462b4da586f2011c6d282570ee6070c25b8f0d01e6084462b84a92b5112de10d8087010612da6d2d5ad08823694ad55587ab0e550c3c58aa8ab5b3364ad5c2c906f230aca8b8ac10e9e2af47009279194e10ec6e455a980760424ad3c1dd041e095225bc4b700320422ad2c49317b1568e2428f2eab430dc47b8559d81aa0ddc2ff914902950a76acf86b3010e0a74ace87b6ab3f1acc77c87c12b3b1374803559b9ef2254aaccc7d505c20b7c2d78cdf135534561d58d14ab2f189c6755595947a30e45075593943a30e450155918caa28f2ac7c11d26f6454c0a15435a86a29dc4fc86f11b9d50d66949434ab1b1774565558b99c22852ac4ca4f0b962932ac3ca791b9e2abaab2d56514f9561650f89d105ba55b2ac1c33913c556060f686b4989700546254b6198ae01745b0557f8e561cb444748f3802a004400988f2aafb27b41aa89d0a2a31cd48a8557b98be2782abcc6df198555de47f89d0aaeb29fc51c8a2314f607344f8556da212293aaaaca7f14f63c0453a42d185a22aaaaa9c5eb0bba2752a95c0f9229550161438bd6a32b1dcc634c1c3043509e698b8abb2aaa15cca9591952a8609e463488811076162438f956d2809465655d93172a56554c98b919498d328bc6348a16aae7289419a8a0caae328bc19a8a16aadf0044a5b556d88ba07ac35d427784ee098aab5c1eb06e60c120c3c0370066061c4b45569957622029cbc6ef0de227ba81dc17515762f5c53e4f3b9e762acc9cb8a9e9e773cec81d89feaacf1b8c55986e5953e1ba453546e38dc61b94536556594da11b45505133a2661acaab0c0192ac1558e2ed8684aa1f177451c47f3949a1fcc51146e38dc6543aab0c4ab12b5557e02387caaabb23f40f4806a99bf196c66f5555aaaa29da566c33b1599493e5fe924eaab70cec9fb4b61a1962d84404555980663782aabca451a522902aaacaf914f5554e6948aa4aaa3254c553554f99522a0aaa6ca77195229d2aa5d51d14ce55263748a9aa67728a4501891713d149d693a933aaa8f342453d5545aa42299c3778aa6aa872b043aa5541858e1ee209bc449026e1112a9fc90f089154f66548bad13b542ae2fe90aaaa77407478755398ec249b2a2cc367008e482215fc2bf28b154de023918ca72f1bac4fe4ad195462f745554ac595a22b1450c51bd8e0646f26ead3971baa272aa9ac1e904a13c0e1bc8f02aa67079435c5513aa2629025e6cbcd08b554c655886891545464e50b86e3142110e621c843f23252d2e4e68b4b143d54be3dd8297013554b65378a8d17b62a8a823c1ed208d54ae5558af915695456a8a8a2aaa531f1c6825527aa3a1b7436f873f21ce27baa92c7d915f1548e1968cc2aa431b5c36e8a6a858b0b140f3825899cb1554672551f83c61ad2a8ec6d10dba2992a8dc0d306193036368834718195466162825905061eea972d2e51549545e1b990c8aa2b29546b88aaaaa27284c1d08aaaaa23471c440550f8dde2992372c6e51541374e0da8dd2aa1b2abc5508725156d542e37486eb13dd542601c803f29bd541e1a189c8aa0b06ec0bc950382fa1672a80c6871dc94b9654392e514d153ee3438f1ea9e3031c2cf42498bfe463c0698377049217fc1bb8ad90262207aa77c7e1150553b62fd8ba6a9d7340c52b54d38bfe44b2a67ca55149e292c4f68f1f143d52ee2fd94ba967f1bfc59f54b58e4631da972cf1f13f53c4678f849f0fa23c427a3c5d30db63d1a58dcb1b201207bc0348488a4234844736511f947628e49728a1d223e273a9e7d3cf1421524695581baa90321ac5a6545794ba0f9c5194c4d989a29c29e7ca7525922cc2977ca7f0b8e2a3296fcab125be20ea965ca6114d6320c53452c994220b54514527394ea2a0c94f8ff0937f1c2c1bf89bea353515c533510d8b9238d281ec8f113c9186652e8619146539765278e5d143d30ce619903d14c943467e38af0a07b4f3c54d4f25a21a282a78acf6b288a0f9c9654e93850607d272ed10f13a133ee749894b1ec233ec0454e11860e01ac66ac17908992e2e72e8a9a95bb199c359851f00d52af67088a8491e327744f090d513b523be5c58a548ccf1adc14186b28c334f545fc431d9b1a28aa109c37f1d6d06667928abc8287))) (q (q (ReplayFast.packedGroup 6 0x2dac22c8c6721fd116655a862316d60dac53d94b301620c1c220c395044910962208aad0ca61094466886714b21fdc22c44a7a1fe034c4298f5b0902168a22ccbe1105a2912212c5a50849110638b86530fee505221dc7e71b2510e69ec9490884b182c2e286010bfe29ac53d846d0fce188467142c58832236c2b9904f0b56378400284a6857b527ca4e4239904e3de20b8c06b170639c207ac1370bee180401e80f502e204747bc882525b2505210dcb9d002905c601e80f508b204dc2fb85fd0c0217141bc804702e20b0c03595b7018a2d04462823908ea13a42498ad5104e3de42124171807a0de461584590ee6079c03581dd06f2011c12b803d079204dc06281391c9256b410d817084730f2426e84d517fa0c1c22d80c5118903d61e48459026e17f41bc82c90e12209c58e91cb2202148c324403d826e18042fe85c506f2011c01e80b12b7256d411c82c901ea377a11cc04706f200f405895b9026e180456085c50bfa425a113ca7f151a2a643108c0482e311d400a84a92b7503d6183803d0162089c11c80f506f23a9c22c8da5008e56e409b86010b8a10a421f8b6f04f20a9475f8170844f03d41bc8ea7061a10ec3b9417195824afc3a7403d826e17dc2fe86010b8a0de4023803d092605c4adc82271516553c5424227a62e4b6415e8a7d044e2ada15ed1f92a9909a66548a7682e304dc01e84d109ae17dc2fe86010b8a0de402380c5027210e456a817103ba0c0c01f84a9002a086c12b82c9120e21b43a78abd088e1004134421b8472110410d41718c0217f415e8772807b00f40a0c7032a2d00f609b84b70272031422c814102e2021c2fb85fd0c0217141bc8047058a0af412b82790ee6070c181803d10da327225bc459028205c404381370bee17f430085c501ea0de402395b91d4e0b1415e827916de10a4183445981ea0de406781b71d4d05061bc8ae901ea011c1bc81b50282020c09b85f70bfa18042e282c5057a1dcc13c8303088310046e942bd85922b0425b427986f2011c8ca825682e304dc2fb85fd0c02171407a8379008e05c406280112b72369415e821f04f20b16384811d120d09e612b89bb04f215a43dd852909d109e6483874f157a09a6415827882e3011c1bc8269026e18040b882c5023a00f421c805d11f2242a21cc0f5008e0de40a082bd2b5a0c0c3b942c5826e17dc2fe86010b8a256c023837904d204dc2fb85fd0c02171407a803d120e07ac4c98773043e4c242138e5a807b0de402382c5007a01aa0b8c04706f209a409b85f70bfa18042e281392b7236940b889070e1200f20b8c5f70cea17f43008047023a00f4927919108ea05c429184e8807b0de402382c90ad2377c2748475007904de07a8379008e051cad58f030162034c06281b5026e1d8c21c8269088211644df8143023a14624dfc9bf0a33463427594df0a420b14035445981ea011c1bc8147018a1d8c78181b5087209a4220813701a602c4ad5803f08b2146457589bf8e1626fa575c0f51e06011c1bc8147018a56ac06981370ec610e40da8269088200fc22c8519002a087c0d1918d0f12264c2aa81e700d615a47bc8abd24f2171c3414519828604740b88c09231911062e084ab255d10e63b180f5240a04dc023837901ea051c06280d32b5610e40a1811d15762cd422082c300d6158c27784830e9e2b047119278888303d40238379028e034c0a1811d018a56ac12b8773038600f40f384a90a3201aa21cc08701ea3c0c0da8379008e2bac38594cd1d5610e422092a9247d2bae09b80f5008e0de40a380c501a602c44df8b352a2e2baa59ac379008e0b242b382570ee613b40e184a900792bae55d89079582241a4dfcabb12b71b343818907a57e2aec98b958714f91d8e09b80f5008e0de40a380d30ec64adc7b9476381ea3c0c0da804706f2051c062867504d21d8c07a8f03036a4d42134c1dd15d6004a09bc04706f203d40a380c501a656ac5a088c507923c0c0da82690952005415e8827026e377c1518c22826f03d40238379028e031406995ab1682231478181b50952005415e84ab092604dc03b8f79120e26fc55d8425a4022aecaa18fab156504de07a8f03008e0de40a380c501a656ac5a088c5036a12a400a821f057a12ac1e48829026e219c55d842503d62b040ba88251c2e40ecaa18da924ea291a212c04706f203d40a380c501a656ac59a4269808e0de407a8147018a034cad58b41118a0f24134806b03ce4a0a134c47509d6139c384922e81eb3074212909501ea03ec07c95ab29aa2d0401d84ab12b63074134870b023a109484a95ab29aa03d45a0803b095603e407d80470ce6021c2a1821b09ce3f8c23a806aab570de406795a9836e3bba57fcab315522bfc55754d5884a425413492b78e061c2c38492b6884b3074a6a80d30b3e46c42938424a9ab09a438592d9023a1b3406e8abb29aa29c46c18a72a9ab2aec71194d4ab0f36a4ad8858ca9ab2a5c6c18a8a9b5315d42b98a809683077459ac3c9250512de93c8dcf0e9d09a660e8379008e12dc04280f901ee06d44c98dc904d2006c5a04269896e30741bc81b51dde507c02380cf2b5e13ac22c808501f2463407b878903ce01ac2918269033a0c0c4508dc913262e9c5608abb2b663de44129586896f30741bc8047166a3bbcad595b9036e2e9c25b8c57095a) (ReplayFast.packedGroup 6 0x553c385807b1012242c462882521961b9c47955098b8a004c00a80112a11553eaa790e32a86004c00a8011007e315c599956d8ba6252aaa7c4110b8a005400980110072315c60755438026005400889472a86171c4a55543802a171400880131c5d3c9e8608f270bce3d82793d0c100260054008803f18ae3c9c2ee8b33128d2d962e7894a96c31f646f388df16c201ea46fcbd70d9a0cb400a8013002200e402e808b15f21b7c6258b6511bd2d8600a80130022379c6b88351068e2d8449547f18cea020403e807f090a553c4a587f100ce01a43ad81710d721c0c37f808b023a20240f790c11f36231403d83512a851fc6040807d00fe121401f80390ada1fc427485c50bf617f436687032182438c64d8808aa9f08a42f786430fe1550e031894700fa020403f85d123ca203c6f38f610dae240c33a8c4aa8d3179c5eb4805900a20721c6c38d259b050c84b438da8d20e341ba84212599531637c91ed1e2630221c6c38d06fe44b4402c81f0e0e21c21c6c38d105a2012a34caab210a51a4aa18aab0be228cc3fc8ab10c321a3c37c8f13298951a655594692a8720b464854f18b3e149c70e54d5a95a4212634cc6904b152ce3ee8acb0ea24e9aa4ec8ff13a55246310902aa81b195469053eba41e110a892c5f106ee56740699283028e052c4339124a7d30ddc6a78fff032652429a8ca73153213446fc53318ab22a4a81fcf0b22ba4152308c5e9223514de1b48eb6813f0db41df4005800a027c308903f0a6e13da984ce1d0b3e121c32652d994421b644e685e90abe27a488d90450c3e188422e915314454ade51592d31ff1446e2af911aa5531984a1c52838bfe56741249251231e49d6293864ca49f0194326523f8caa2a62917c6551ef548169f58a56821b1fdc08652018fee16c2642cc850245421652e9085146532fe4ec8a5113ea0d3c65f51f9951a188c54051999cda02a49085195a25228ca45fc8bf14b946463ff8a8c986b17a461a508587ce421287fcb7d14a1405e51389d914a20ce480b48fb90ca21543ac8b1d0eae03542d088fb0036122a80bc5c51c1a2a044ec8a5113ea3cac80b4b6d949a27545b68a38a17b43fc5114fbd9ea6457c4b68929144e2a3c4d68a3d13ea298c3fc87e705ba1bb42368589176246648b490451f7a07fc85e515f835a195433f50ffa2ee29ca84bca5d146645dc54c508f974a289281dca830fce29c27f1ca3b161228727e8c6611fe139e6ab689d09b5339e46d48a709ea73d4ca064fab9ed628ca7d2cbb1276e0c627bdca8f15321c945494f779e562a02782c0d903022152753ca2707ce294273ccda91cf139c67bc88589cb729743138a4c9caf3d4c5d84d95810e0b2a60ec3e70631261e3fc8dd290bf1fe442d44218e0e2d5a138c85f0ca22c7c06e8c1c84a7195451340d78be2035c2ce859f0a4e122c00c84551eee04140cf85ba81af17c4129865123b22c7c054924101ae1154033848a84a72cd42f8881f065a0dec9c880b110be36541298a5d13a2287c16a82f905ee09c445f85f1103e0dec52585e9166a297448c895d0cfe069421083f302d122fe311882f14a110863fc885c84a72cd42f8881f065a0dec81180b127223654438878f0096087445f83ab13ca28cc0d682d507ce0be421081cb0556094c0fc8986917f108c17b82f305aa4b240ec8955144227340d685e91e0a0a2c1f583e9117e229444b4d959b2a281a42fc85f0ff23d3a60ecc1d0ff2217a5a0c5bf0b76067c5a04d9397fa3fda60eccb518392cd616785f1103e0da46c98867166a20944148e49a5a637669ea8dd39cd2503442d4c1d9bb2217e50189cd143e422450e43d78be23072167cd9310ce2cd42f887010e16204c167925b07ae03ec8078d3f18121534797815b220e19cc6a7840904820ca21ebc6cd10ce0f5c5b191531812037441292d31c924f54969885f1ba50f5e96988670be20f5c2dd8651104a518242fc85f14a628446028a289c93509c52c8a1718ea28ba42fc85f18ed374e5048a4b144230161f38c7490bf4cc439094c1288a31d452b43d780d23fec1eb42cf9b260b3c1ebc84522a50b3e6c988130e161c046048c05059e217c5b1885307ad217e2f88d9310ce1c2c4098c090202040c42f85bb1c3a03546e98f5b1bc30f5c0354dd38a5211ec0988829296e19cc7ab80871ca9217e22a8bbd007e021c7ab882908150b3e3858c090e02301408082cf23b23fec033864301ae3872167c5f10e021c2c4138c09180a040c6c988130d9a219c59a86510ce6021c16788450b390b3e080804b01ae019c032848b059e006c41481f5049e07e441293d510be327c9f48f7a90bf4b7442f4c098be230226c9c5f12976408c40e94d30e020dd41b48c1d95d63014604d08f163d30162f88b4117fb02140cf8bb7977a47625a0cff7020a167400c864309152cd6383886520452bae2cf9241015200644dfcb1f242616fa3ffc0e70ffe264e2e98d8292b71c1c40f49078bfe53c247cc0b10b3d236e3f2883a8ec707b403546758ea249b224ec499093a2bba312c0dd062d14664358bb689bb18947d244d7a2be2f5c22e8fd089ab29d43108a8e89a33b0454c862114fd12de508910b151d116626d804c8873194c553895308a229aa11dc36b21fe3edc06985ff1af2207c11d824b0646395c21c814a884b109455a86230d32)) (q (ReplayFast.packedGroup 6 0x4a9a9c3d4a3154d4bfe53592d19c4e2a7a21cc43915114abe88589d6a54f289c50188cf139912de25b89daa52f184454a52559a42274a920ca5f14e6347c5385211942e272c50386111411032e065807ca40f0b549534f178cbe3c5a825d35f060e39b40f083d88e3729ccaa38de28a171acc38f835f1de207ac40b9181175640dc083807d0be216dc0a1845b10861c6c28f850b010e085419183dd240e412c55552078fea481c8d0944710b5481e3fa936710b5205e1af91810106067494b44f98bf2205c2f88c510286204498c84bf25a2460403e81ed0d5e16dc22d850309f2435c708d16f0895140e95581b889f30fe491183ff0a0613e490788311eb63842178c7e30aea178c17e85890c6a02ec05a82f0a3a311dc2724f419e822ada56fc48b15be01f2890c6b50d6607b4243806aa1c727842f28a7aa197554c9fd50c193b20bbc4eb50638caa2a3a6f0ca8f0eab4d4454a43fd87fa0042372c621144d186e799861b11011b8e371875480ff219c5ba407d80fa01fa371c6e30dc902061b68f7123e6378203fc08100fe00422ecc5d917ad3e6e1be85f9104531a638385ff230a012c63482569f0729f43138a969edf3de47a74f6184ea0b32480c35f120138be1ae8ffe9bdf179c4404d8589622ef400c92409abb1d445f74d518bba2932685d14d236133ee8c792510a4e418a0dec0471a9603ec6858195037933c6374946898073d4c5b84bdb806600d467789549723216414a885c96cf0dbc1e4844696c3174433f4b318e062f924a5ca6b13c23aac4fe490385d21e841cb82f51206504ca31494794a227d448b8a8e92570ba452981d72811240e5988a749203361454148f386e22d7a294c5290b3523a6043840c91cf11b44e948df8fea2172462c35f060d20261d48a268fe327745428a771f0628aa015cf7329bd00763f09254802b53742fc93e9199e03ec12084590b81004e39683b11079004600e90c111e600ac0458809003a43044798015002600443f8807b118a33c486547f18116202400e90c106a2022c404801d218223cc00a801300222fec601888125fe3d843ee87f1128d14e63f693ba8913045c3c085390d91022e00e90c1091201ec4798013002a00445b0890311be0cec44093f7101e1f6c4a392ff0fe2022c36e8f6091bf315c00a801300ba00444958327003a4304479832d06b635444404489803a430424488f311be0074860848911e62202467c57511fd122600e90c1002a004c00887d90fbe240c46290ca8073007486088f316c100ae5b08b90803b004c00880150056007401c894b0cb21fdc480885887a719447a54039807244840098015002238bc015801d0116050c3fe8f9b1202367201fc6210d0900e60098015002252dc01c85f921c6004c00a80111c5e251c62b805d165e432c05e85f51ec223cc1b2836900f620240d68c368073004c9c3402b802a004c008802b1c5e00e47b08013002a004401f8c570bea050c33985c080730044009801507a638bc015c94b007201ec0158b7d22410f4e0a18f9b002a004c00883d311ce251c3f3846d11e631b21e9c4b90df20f4c8659489091247b4015801500260044474448980260054008894702863e6c01c83d321961be4a4484891722189c3f1857511e633fa244c6f910ca1d4435984890a4201a4a7c43d38026005400881431f361be44a3803905d2233c30f8627120621943a8882910aa0f4c24486b2919f004c00a8011128e050c7cd85750df223cc46789030ea21fac6f748cf8072356403d403980ba0054009801100722c6c404886b0056448446790cb06e22d9c38286f91ec2239c5ed894b1a6638bc9084bdb81161b3410187f917b52d9e02e80150026004401c8b1b119e2cec8654b1b8e0e2d9a467c8f3119e35744178f9b1ede2c6c4a5866119f531ae2368c6a96373dbc7b08013002a00446ae894710120ba401c8c571636239c00f90e306fa17e497c4b1b8026005458d4f6f919e35744178f9b002600540088947291e19cc871862119d6252c2fa92ae9abb21ac7d490e30022004c00a8e2f1296202401591211aba022a5b2c5fb0a31233e00980150022233c015912107da202419882d50ff2481a015cc57002a004c02e8011165e432c01590ad11ce1fa4a568c5700ba0d945ea8b2f1edd00ae0088013002a00ac717894b18ae01745b24e2f8be238ba5b2cbaf065500ae03d8c5700ba2cbc8658015002600444a3802b10ca42d45c8402b80260054008894716ca0da462b805d165e432c8e890e3017a01ec1a294031296389400980150022251c4048c5700ba2cbc8658f6100564bfc58dc6f91635500e8e890e318ae017459790cb002600540088947280602f43f588f319a5500e0a18f9b002600540088621128d47461b58b649897194c4a948f3802a004c0088f2723a2438c479836b296d23cea0191d121c623cc6258011002600542e28f271c5e252ca4785cf1ec1500e0088013002a1714717894b22422df403d52079616022a8e8c011002600542e28e2f2ad92d9600a80132add242e3f2832f23a123ce4798f610b8a005400980111c5e2d92479c78f1e4e17140098015002200fc01c88f31216204ca6f490baa863c9c04594bb101200540098011167e239c62b803f1666252c3b785d321c6481ca0148f38f1e3c9caa18015002600444c188e72a12) (q (ReplayFast.packedGroup 6 0xb2c0ba87e3156a1fac50b87dd15661f9c54f87c709e227842ef8bcd0d9a1bfc3808aa713fa35743ae8867104a4a54556881d09f24df23aec17505961d726aec701154e20a452287c306e20d7c8e14bcd82ea0b2c3f18ab50fba2acc4148a450f862f3483b8f48979b05d416587dd15661fac50b83710ebb1f8c55a8829148a1f0c7a444f1859605d43f18ab50fba2acc4148a450f8613c44338f4889e305d43f582cb142e1f7455983770fce2a7c69988211512554453542cb82ea1f9c3ee82cb154249fc3d0886509e21c14712903b0eba4c144ed475d8fce1f745508865206e28a441387ff151d13c60ba87e70f4249fc3ee8aa1104e20a443284f11c7a1d742fc9063179a2cec1b883c917e62154183830503024864324801700d207c25f9c3c9163a1ea466a8306979b1f0c9bb475d82ea1f9c93f8a650bb6209c7ce92b489e305d43f3927f0f421f7455088652b86219454d8829147e38f45e390b285970b2c27881750fc61f7455b814315321d748458bcd23d2523c8c889e4979b05d43f1875d0fba4b3455b475d82ea1f8c27893990fba2adc0a186f9215a2eac04b8a5d0b8a17d44f281ad044d13c60ba87e327321f7455b81430df229bc278886b0bb61d749fa835f1de22eac52e8aab14021b847b281cb230203745e68a8d0bf22fcc4f24bcd8f8e44da3aec1750fc6425a278c1750fc64e643ee8ab7028656fc2c89096859713c40ba87eb14261f7450c88650df21d4441486b51032206c502875d0596279c121959e85971f743f58a190df2219440c87510d6a0874acf829d853a09f4165475d90360cb43e487c3169a52b45018fe713cd13c63a881750fba20944138d5d078627fc5578a9726de1b3437d8aa914da1de46258a8b09e21d741e48855179a18249d39219002e4aea9d3c9c327e54aee90c801901524aeca034bcd8d9a1f143e1836f060a0c1c0f681e50d5e0314945807d0a3a2f32278c1750fba0f0c4148a470f8613c29b7c1750fba20a41e18a470f864dbc278c86909e14dbe3a886b3283205d43ee88290786291c6ae89ff0f921f0c3ae83c910aa149c035818113860c1c518832d07da2c2c554475d82ea1f744148a470f8613c652d83e1186221721e1cd5d0ea2164443286f910325064acf829d059505d62788801274e4ecc3e1875d023a29cc32a817507860f249b7417589e220043ae811d14e6195453b87c3294213c4400875d023a29cc32a86cd14ee05d49d393b30f8e1f0c3a886fd0df627c452f8825286a29e45268fdb2346327c4348a2314e207e442a83591386333c98c92189937033c64d475d8eba51c2a59c3dd16e551c63e184f1274e29dc5269435904a20a4a385227a26227c264dc35d060d1d7653b84f1100205d49d393b30eba2094ae890e70d661ad453c89f103ca1b7c7ed8c9f144607e41ac89c3064e507c23e84792516297c91389d48ebb13c49d993a7100205d43ae875b251627543a387512966432ca1a81eb193627c2a1aca7b14f20f24974830514460db4a1a55d3819201f2ae8c75d2b01573e62494f8ab9b2c2451155cb8de63822ae4c65514e5571e06e82eea76b0d24090811f034a4ed2278c4f114f93f962fa8fe4ab8b27c45118b1319e9570e5e587a10df22062ae0c7a9089956fe9cc927f0df240da278c14314e629dc27895bd94f256ee32a878aab73219c77655b7949a27540a18a732a8e06b432a8682ab67050c53991e514ed15be438903689e3050c5398825273213c42b791f3149a41a451c87c3198956c63b183048adf209493f93990f8615bc0a18a73105a1644ad5ca39198a2932900c65901ba48022b7c4f1104a4e6493f95ab03da01acad8856f0dfe56da2b7c825273213c493f95ab03da01acad8882d147215bc18380c92b6656dea73882514fe56d60a1871aab67209493f939903ca01f40f589d513e211e47858a770a162c4c511833d0f921f0c62655b186ee47f2ad7c33d1ad956ae412927f2b563d6639f8f58ab5720b451c882527320c142b7c35f06e215baabac447059b113414d82cc8adf29341c383752ae915169548a7a8a3719547aa44f1904a13c20b8c6ff02e113c693f874909e2120c37f86b289e349fc0a18a7314ee1f0c2788f070df23fe453d44f1a4fe146c37c86af0e92050c41684f10c8e14b42b780870a8a026c38e44f1828629cc3e384f109a21954306552f8f8a2bc228dd27f0e921acc624851b14ee050c53987c31b3a20b43b3876f0e3a54bc53d556f8f86216a91cc3672471383e3698e0eaadb17ec7894bbb903e207438288708f0f1e143c38010802b0dac7ff8ccf17760052aa9c19303220caa3b8c871103514c636787710a621e4aaa7c3a9151123a604288e8aa87134441d55098da23c3a93ed4e71c4a49f2a6fc36117a952de06881830b39511e2ff837701a6051aa09c5ff06fa207aa04c37d16bd102e042808708154fee7bc867ea7772a7c6908a648eab20bc9dd837b1d021d5473a8a0f142e50345044755905220bc3aa8a6b14c629bc00e8a648eab4fec32a875520c54eee4179409277619545078a9510520dd44388e8926a2418aa04ca0710520dd452e88711d1223ba9ddc82f277620a41ba88711d023a249fd940394d629bc53290d514cd4fee93f8de11a424bfa9ddca171a4228242288d2713954a9e740804aa4ab49542fa94cd174a) (ReplayFast.packedGroup 6 0x643288190b8a206c19688251052209c0f7800109a60d7c71e83712546240c63589cd143e18847de4c6b98d645dc51a4c6b8aea0b74752490393ea276451e8a2722762a42269c865103200042e2881b104a20a441381ef09a6240c3ea8cf918d62a3c4fa89d90d1a29ca635c7cd0aea29d432a8b6d06ca4f8c6eb490392060d9465a8ec90ff231b463593e30caa375e773886298d731b463589db0f4238da635c0a918d6442c5084c6b9bae53dc6358a089baf31ac4f74c6d951e27d450789d929ee29ca481c4b716da240c53189f5141e2764786868c96db282c526905d13e1240e0548c6b1bad134e05488190b8a206c1968b81230a12dc26989d513b21e8463644d39ea6134c4818cf916da15d4528907d14792db65268a39072e2db267cca0f0aea282a481c903141e24ae4938a049207422c3fc8cb512020e5c7b78e62920345dc51e45cd93ae277c4e989dd045b1de4578400190ca20642e2881b065a2094414882703de17d46d48f7900020d7c71e837112023d4c7d687f1045a4b0467c422d9b523f8c2e68cf88003219440c85f50b8a206c4128829104e07bc00088190bea2e048c28f4880033de46d4832d12060d9473290b3223e24ac0008a0d14e24abc54040018152000465585ad1f1e3cac85f89cb13aa27344e4898920ae08b466f83ed1f12222c3bf8862a17f02a470a8a032216288a495ca7512562a0a859cda920be32ac3448a75125728a488789da920724ac05490b312064ae450650b3940a28e451d8a3d139e1884675492b940e27b451a82d71255424e04280830f19422e526910b14a141865048a3713de245c525490385ae240a82ec917147140ee4f582d713cd40165028a392216273a7f3ca0d1fce27ca7f4ca5107c228f27f3ca3b122e293a7e0cb9f13e502be057807c9edf3dbc9e7868914ae277c8028a7889a7287c2698a1c9a27281451d8a3f1a2629027d8c7e90fad3eb6ac28a349edf424c5084f518aea398a7a4ce651edd12de25b8a749e1b0b5c51c801f139d3c1607e803a9c3f3e5470f4ec9940628a44f4905d0d1a288a752d2d31c2e398e05487d6988745dc548443787da4d721e1ca850cc22a420f7c6f910ca20642e28e630df21d4435a827d0d66117443288270786206c12181ef053a006c1b2837d086e215430f85930152310c2fa8f791b523a942c495cd14e13a96054858913a9398e3a886f910ca567c40c4dd1854a0a643dc429dab3e0a7435a417b810605ea5cbc6fb286d239e1928b970322140a3f5c9fb0e4a27da13ac32d1efa3dfc4f3834d139209d43f687df04b620bc4f542758fda279c3ef87eb1ffe27d44f987ed13ce1f7c3f585d10fda3ec46c140f38886239c0328275072620bc78691ff01e60582473d16f06451fae1fc800313d50f2e1e58dd08fbb0b0493347a191ce2752030c06123010b2e86b90dd165d05d61b99400815302a40ba87dd262e0b2c3d0876b1f811e8605481750fba4c5c3e18c3110b102a63d080a9104a49fa3d0c0a902ea1f9c3d08a5324fe20a451f82cb0f1e1f0c8308d9a8f4302a493f8825015205d43f387a124fe1fac532886705962a745e385f5190640ea3f5c4b901520b2c3c781750fce050c83184d5277502a60ba87eb01524e6476481750fd602a49cc82cb0f862094ac54dd985660f847394c898cb22832423d09125f502a64239369108e1bfc73185f501523c2c1af908b02ea1f8c6ec804914020b2c3c787c50f86382455584930db63222731c0a902ea1f8c95280a9059605d43f187c31f59376642380a902ea1f8c3e387c306ea07ac75684511d6e3c2c4f285c5151a376495285ad01ba039c845943b08562e226eccead059635763c78870908f050c05481750fc629bc16582cd89a248fc69040a990520b3473188470e0202a40268d3310ce4fa46ae496f819e42fa423ce63059a0b2c3c794dd009601fc4b7835f108e07aca1d83cf1d49211e0a1807f1cc6209416588470f8619547f4496f859a01fc73194dd00960b2c3c78dd92ba23a94413896e9d4b07ac89a496f904a25ba731c2cd10523c2c1b8835f1abb20946ae4e09805616ea6ecc827104a0dd44b7c2cb0f1e1f0c423865528c1211e5288a63152627d43b595ca815320a4165878f0f8602a4628837106be20946ec40a9859a20a4054832d06e20d7c41281750dfe539c0a1870105963824423896f13da27244fa89ef0c421842423d4eb1cc60f7c51e8621108d25be165896f0f921f0c5858e63a5b2289a704c7011482277452a89f91fde44e24b7c2cb14ae340c52a4847946a273c88d8a368153211c36682cd1052209470483c910ce30ac18286ad197e02a40a182cb0f1e1f0c7a886510caa170c548896f1525382641288291abb0b2c3c787c31bb1211e16681430e021bfc366882905961e3c8c080dd104a211c5e584f905961e3c9ea8d5d14a2298c70489f49abb1f0c32a9244997f0c0c7824847904a050c38086ff1052219c42383070162539c6ae8655197d35763e19244859b20a46ae82cd02863de43e1882524890b361af83c910ce2d344e18b431dda0c1437f81e51d4a180a09fc3c910ce01fc3808b5f060e04fc09c81ed059a2d9a6aec829104e20947bc82cb0f1e1f0c7a84bcd904a2a1a278d3e51cc50b2e0ba87e305962ad45e684f099b31c0466c4bcd904e1d7632a8a9489e3))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x17140c388270e0a1c1c0f789c319ee49ec7c98f7919ce218a67bc58501524c4467b8ce78b0a02a48d48ce71f8d212e42595c09b170c941918f43002e085267bc86320c633d63d0858891d7298c7868a0e8f43161423687a111d6298a65fc12f0f4d2f9e726801091d7442c50444b780021c1441384b714c619544148a4b14ce1fd45f08a36896f209c43284b7105223ac5f38fe9197e34cc66acb9f150132fe413882900022a4438389f508da1614054890306be31ae9d284be97cf2f9c475c1ef14a607bc4148a3f104e2a3c54d87a98fea331225bc585104e07bc43287a911d641e425b88650f5223ac83c882700021c1c5f389f5141e007c4ec4be78b0a02a45acc6211c4d23ae41380010e0e07bc47589178b0a02a454789f51522420450748eb905200042c281870e0e07bc5c086611c3e33dc5098a5513f2245c52047a980021c1c41385810caa2efa2c0c9f5144e2a445288cab141d061e41380010e0e1f540c38da90f3a2f0c2c087a90aea289c10188eb24f633d452848eb8f5215d42c08001104e1c1c41489028f5316040008827030e2f0c0f787a90e0e2d6452688eb0396518c1b88be696b31f54ae248eb830e00043838827178616045898a230e0a1ffc3ce8da90d9a21947c695af0af916060008827030e1c143ff81ef0f521c1c6d487cd0d9a219483c858111d633e41af8829097e072c83795ab14e523ae413818700021c143ff81ef0f521c1c3ce87d10d9a075c59480010e0e061c3e682e91052134a2c0c827030e21946d490790afa0004383879d0e0a1ffc5e181ef0f521f543e386cd16860d942e29319079633e41a48b5903ae31ac4d28a730b020d2402082330aae07e447593b498d71f543464bc3952215d453b47ff94c615d452f47a9951e15d453a479d93ea15d44f8457d93aa15d44ec44cd80d2019432490c68797270c5f98cbf1785061e000870503de21940c38c6b16860f2c4e183c90ffd0f2e4138c6b030e21945a185f10b8a20941b28fb710521f3400087050e0e1b340f784cd150a2a1ca3683cb08020c8c0fc8e40879731ac0c3836510ca3edc00087070f3a15f458383cb218e168442a806b0f5233521e5cb63121e0f2a2bec7570c8621542d0909f002e4e72266c7c70af615f42bf8a8f14c627d44948a0f13b225b44d68a3d1522075c266479d830e31ac4328fb706ca05ec0088827168617c43378f790f9a000438281ef0b26362c3ce8855079a2c1c0dc847b0a4212cc2a987670f461e9e6c8844a8f3b1e9c3ab879d1ff6154a635c18718d617c443281ef00021c1c3828fb717962bac4148d850b76194441287cd248936166c28ffb010e153c2a080690eae513a635c8290f9a209c4128c6a9a272a1464f8a8699bf283c51e85a9922e2942246c0e51345061e414882700021c14383804d03de061c2468b0b092e31042bd8bbf151e298c4fa8a27152216a4a804b0b8bfe00040f788651a6620745df8651163e16ec094859d0b3e190c7fd448d90ca000438281ef0d9a1c1c4148187104e123424b88250be22074196894509262c2c515876d14592c2e5858a9122ee2952585cf530faa1f345858b418eda27ea4a2c5bb0b7e2d040cf8ff70b3d125e5278a2513e62a144bd8a3a830f209c00087050e0e07bc4328187091a125c50688fb86e22f1c1e483070fff165447d449790ca3ea4000870503de17c46b383d6891b1f442bd8a6313ea289c78f8a90830f21947d48825104e000438281ef05d20f5c0c381ff944a15ec5134187904e000438287070d9a061c4f98a851fb62a1a0c3c57b14c627d43ff89d881d300045df87050e0e1b340f7886501d220944148e171f52460c16a85cd07da0ccc2468e3281d307bc00087051052061c38386cd01d1061e1f68d1281d34b4c16a80e913e23f5c53b40e998524b4c16a931b199a061c1988b0b1c660c4c18a893114ce337c4a285ab03fe07ec0748496999b27bc4f98d0513f131b60f78a11259228a40f7800115361ff438389f70662080c18983ed105228fa5dfc0010e0e07bc9698c6d142227dc5148a53177e2a6a636cc6d188728ac52a8827188531b6000870725a6333463689ed143e080c1988e57105228d2636c0010e0e2e944148c6c9c6b15d46bac46d0bb638d2666c827141e280c8bb8a0699570b5419894fc98db287c50189e9122e28725c0cfe715052db68308a6490132db453a47ff9e222a42000c865104e20a440d8819065a00042f885ff1ef21ffc5c091851c7a3d4c65588091ea632d473c8f7916fa32aa3ffc82710ca206400085f11ef217fc2e2881b105220043ff835f06e2405c6368caba11e293a636d47f0af62c248bb89d08fff209c4328819000217c47bc85ff0b8a206c0f78c6d06ca32ac3ff8a831452276c6ba8a8e9957283c5068a031aea272a3ffc1ef104a219440c85c5000217c42ff88271ef2206c636836519561fa43ff4cab8fa2417c3448caa8fff219440c80010be217fc413881b18da0d947328829196a0cb441287ff144a386451347ff999a28ec51e87ff139d33361f68e33196a399424689d913be15ec7cf4c6d90ca206400085f103de33346364dd78fd2316a666c8291f2a1fdc7f34c6d904a20a44138c6b9ef24912000c8651032206c4148827015200041bb837d0bf20dac6668c6b143a240451a4c6b9cca096a269c0a91b0d) (ReplayFast.packedGroup 6 0xfa1e1c3690786083c03e8f2d07ba209400093d6878756e438083c3299600041b48e810096095c90b829b10ee3a2c03e43c390520f0a1ebcc3d12ce281a1e5d10b142d0f0eadc8825073f000472442658e02532c8be8375254d07bea7395b6830f2cd400081430c42442c4e889e10caa4952095c9df1526442c50a40e993ba2a444e38a1281b348443108a0e80c3401451e403b8fee293a000c86503de061c06c8061168603a4414803b104a17c47c98001153629045098aa50fd20b5c7cf4001904e03644328061168600ec2f88f7900023e4c414882503de3ea407485c50822061c38287070256258448e8a6513de26847ef8a6113a6282451b91a90fd235541a488630946415c1cf8d370e4e3f12095c265078604ac4ed915515050f0e9788a3a84cb272c8aa8a0c82571c1438386cd0f1e1fa498d8d05199a10544eb81d7025500ee41480e901b2219401d818703de02a453a8a7714161a1c51c82d704ca41e453887fb0fad099601d8829147203a40f78a7500021c1ca318a0b14ee27c43828a5f134a2484054806108221b343c789d502570d240208687046e08049979057073e0ae4235887a81d30364030836510ca2d0c41380010e0e07bc4e18265079232c426691e7165e3fcc09583ca80c3036401d882710ca01840748829179617c453b8a4d147257240aac7f517c103a6000870703de20a4288882910ca036403090790076209c00087050e0e1b340f788090be22bac22e88251b0a4764703865102aa337c70b80e902a907de2f489ce82ab279c4f587e9228d03a60748ca103ae1ea450340e98fea375c35340619052209c0748061147a2904097d1e51475018601d8b3901d2209c000870703de01840978947141d04be074806100021c1c0f7926503de000438380e900c247945c0406190ca03647db8187104e000438386cd03de0d7c5e58ea90b8a20941658f7903f201840e18cb1072a04bc6828d12825f27e44ee815514a903a606c803b00021c1438386cd03de21945338a5f1f6e2db41af8ea9104a0b2c82d8a6881b307dc07480010e0e07bc382804d01b204bc6208bbf1052209c24b86610b0103a60fb80e901b200ec00087050e0e07bc4328a7514be27c45118a4d0d0e3c7c5388d331e4907de07480d900760004382870703de49ec0fb8a7514be27c451194fb14e107de4328fa881d3036401d886514ee3ea401d8a7701d204be58580d881d300ec0008a7701b2209c3828707009a07bc62083c3177d036607480d9007629dc1328c4281d303644148187104e000438287070d9a07bc074882504ca04bc51089cd145a094c8aa876d092e124c2f88944825f0364074826500024b4c41487050e0e115c06c80e91052099400081ef104a385c0c387050e0e1b3409781f7299e125c24f8e5f139225ec4e7426590ca000438281ef11f507de70b92d303ee080c70b85cd067a099424f8cc71475099670b8ee483ef27cc70a89ea825f00040f780e9104a385c38287070d9a17c44a284931dca2d02074c8290076000438389f11446275451c8b130ffa0cf49f18bb081b320a401d8187104e000438281ef01b2284c5158a7707ae0f0c07440d9996a036401d81870d0e04bc0548e2b144504be06c8687196a061c000870503de0f5c732812f1f62280a097c0010e0a07bc1eb8e65030e1c1c09789ef13e636e44e4412f80021c140f783d71cca32d4101812f14c22824a2189d2825f000438281ef07ae0364343812f03933c7c506412f80021c140f783d701b2061c41386cd03ae03a4198812f13b219844eb412f840635b206cc03b00021c1438381ef13ee299454d8a751452276c1eb8f11150500ee06c8001007612dc2c280a9030e209c382870710ca20a40978f8d24fa240c3108cf518d904be0008707007620a4366882503de385c2c292d3030e03648c188270e0a3de461493cd01d24b9421b8a1281b3000425b85850152061c432837107922fcc42a83070c3e2f1c05885c50b1900ee25b8585104e000438381ef10ca2d0c1b284cd007604bc1e489c3060a4aac09c93df01b104be41284b710ca2d0c2e28187104e0004382870703de07240fb812e839300ec00081ef104a385c41484b710ca2d0c2e283650b0a02a40c388270e0a1c1c36685a520f219240fc83232aa60f74214890f19ee215426a871f0f421a82097c03b000212dc4328b4306ca161441387051f263de4301812f1b220c9201dc00103de209470b8829096e21945a185c506ca16140548187104e1c1438386cd0fba212c2598b07079200ec93d8be71f263de42b281c903f207dc2da8265142228fc16b84e08b6b1b1453342658b0a02a45ac891683ef46a46738621122d07261918327084e363c65f403b904e161425b84cd00021c1c0f784b3079207dc5838829104a21941b287dd04ca2d0c2e281870e0a1b3430185a526324c4432481f906460c9c0e4923107ba16d42db803b002236f490f4649971616149888e170c92135433786c5193e3794833868d13f519be2c2903b0c4223aa324ce1719ce1b12259c865000212dc1b2884b0fba2d0c2c288270e0a1c1c42a8447089a10043da87a30022387c0c086490a3a12cc301931901b112ce25b836510ca2d0c41380010e0a1c1c93d812b0cde46042a9801b0965387e25b836510ca111c1ee80011096215430f88251686)) (q (ReplayFast.packedGroup 6 0x62e54f80eb08722a245358aa703164f5488c418b81d6059c52c8439151220b40c5443981f630220c5ca4507c20ea44b341678316059ca0944258caa2de21d9c5ff103d062e5538a9f0d0e03ac53586d324f6209454493d515e1059e075871102ce09249b08a95148a08ec32a933882cf2ad4075816712ce285c55384730871059e5b58ab5128a4ca41d94137945e3edc075871106fa04dc54480fb135e09041934137956a522c415882d152a11cc52240eb8c02251c589837d01d62a540a18983049204dc51791d516be20bc8f1413781d62a540a18249142e0b54589837d01d62a540a18983153e251c25c8aa7021626f44be813708a227f209bc20306621b540b382010912062c44140eb96260df420889470c0212e4553810b12fa1094517813705aa03ac4a5882110460cc454f86cd0fd21a1c0eb8e13046209cc17a40eb96260df40858aa7084a28bc09b860b0822251c4be8867156a1f9432a862317922a7c4c18f0b14f62efc0758a8897932c4c4338ab5026e1f945538425145e0b54208894712fa2f244fe833103ae0bd41d882318daa080c118818b0402122464c4bc9954e1a1c5898867156a0df42128a2f026e1f9416a89471d023864544416784060cc436a8d6e81d7171c07590992b0e19fc5c88166826f2c4c1be8601142e04dc2128a2f154e25fc5af881f156a1b3432a8c791e9610e641691d2842f070c10b442596260df43008097153e10e450b8fb508a2109454480fb199e3ffc8c0842b183110e604b8a9f154e10e44fe86d505d21804589837d16be2ad44a3931517870fe419181f9105a4a425dfca891f7629ea21cd1d514f621f421c4b1388a22c4a5b6d42707512c4e4fe8aa7162628bc1018a59128e509c5b690df26d2285a5b6cb1313fa2a9c5178b6d153e47845d8c82d27a92e2e19b82d51a2d2c4e589883306d618045dd4b6d928e4d345898947148a41d450b83770c022eac5b68a951b8a050a5b6cb131066025c5b58601128e291483a8a1717560ddc52c8b870c3e189c53d80d32096168c271959c96272ad44138a950caa2db4544894726d603ec1b58b790649116607d836b15ca2c4c22c8bf096db2db455a4b81a16e285a5b6c5a514b2251c41492a114892d66414934c96830f441834b399f9e2ad2589c3250292051c9ec80d103752c2e2ff881c95b7209c54a49c785aa2dc244acd591216187c44a496790562a524adc34f2029251e3fa8aa690fb29ec4a3887d13c1251ea6d8a7b11b62a5431085f9042624d605492fe91b717e410988b79056212a43ec14322162a5243dcb3510f50ece74f8a94835f050c40f937b0b36187c413881d0df221c44c18eb7128e1b340d7882f001648cc5e78aeb07fe491c0fc8de9251906be96986f927aa050c9bd859b229a09ac30f8411104e236c55689b9126a2ac45528f97145a28548ed87e5150e355c42d883b15d60ecc1fa83f30e6a042ca6b887d0cba22dc0d7868091b71be430f86cd104e256c37c8aab154e284c39188da92b71a3c96993d5104e4dfc97d87e518aa31e24a3c143103e4dec2cd914d104e207437c8871078a07b46588b3725a64ab4005494590961c4248bd59d0bfe243e069911c8f7f17ec5dd42cb9f8e050c16585f10bf651b48d486d301f90b2e41381430ece212c16587bf06fe0dd41b4838d1bca0cb43bc9205288a2fac52b47bf92b6212a165c70706f6003443582c90bf631a404387be81fb46a47c988271f8e4d9c70b87790f021e0c07e890f1bc903f68d4849f0ef23e4c42587071c2e050c1ba8249009652b452b8b7d145a482436381f905962cbc86b80fd1b75243e24f8ed521b2173c32c8b9f192a16c40c494d691f717c43c8886515d523be5528a6915e22a1a475d4ef151921962f884209097050c41393290ebe2194366870b0262212c5b593d518ee500a425c8272652212ca458abd1b56454a404c78b10121db2432c827028621ec432484b904e212a432c827157a3e4c432487b8be2408c43bc81f06f621c2432c6592829212e551882726f24d249528827156a2aac3288f8523b12026328849323b11ed674981f500d220521ebc3d7139a280c1a28a1e8f530f9c50347a396fa28323d0c65914491c9e054883a8d8b11342228193121d1a3683f93fc8cdf0b745b8464986ea2b6a2e6c6590d0516d60008c4513f916061298d208afb394c549451181ba33ba270c7fd196d12de3fe8a0721222fe2259d10b13a5128e380922c892f1954a48445791de297220ac41513a2541c4e54415882a0d241a289ec882b281c1a789e6878702a453b87f51b0d07be0f789e4873f55dc52641ef91fe29fa0c3c0a9262503a634780e8825704ac53c40e98ffa44c497d89c9221627d2071c0e914ed0366310940c807f1c04a65803f01c6209406c40e38036006474085f509560da42dd85bf033e3a4206ccb35000256e438094cb03de000459a8701299656e40a1803f27ea539c06c87d50afa15d467c87ff152a29442af81ad068a2f24071868301ba072c3288c4f0d6d036638094cb166a539cadc800102864fd4095839f015203641e1818713b10f0e88580bd152a298c2c787690abe1b6422e9132807f209401f439f94ee2f0c074403fab7200fc414839e807f2cd400081432b721c04a6583690a6e3a042e283c30fea295453389dd15222a9c53b855f035a) (ReplayFast.packedGroup 6 0x310e36f83551e1d310672d8a50987b12b42fb85c0983302a44404b5996b22a9a5f9c9e113a2272472c89ce97cf077c12782510e06012a5c0cae316b33c3c36f89fc95cf011c5734b399532194c546496794c21fec53340c991f215c438080c910561d1ca65896714362a6453f910b13c9271e9bc8ffc92cf1d1c41588f90e3e259a47cc5710e021cfc43d873f0e8e20ac4e380c90e3e23e4556ca951522476c54048f99d3e1f9450b8a1325522832423c6231a3d1aae42c861726c915c62b8873f0e8e393c42388f9019221c459f882d155915c639f87471c9e211c47c80c90e3e0d945e194a5105a1aac59c8aab0ae23fac537952f15192ce6a528b3917cd1aae2f88f2f0d56207a59cc7e517012ab67db8aad1f262ce49a38be70fca2d625f3cf9304b64b54410944891f302a43a380c911f22f3e4168fea979303ac4f048f98e3e1d1c41589668a17274c285902c908f211c5e188f8977f2ee45484847977e4b4c3a3873f210e1cfca5292d301922f243e287e5108e284a5e4cbbf25a6032412d885d105620b4ac84b3996722a3247cc0c90e8e1c7c41688f897871bfcab64bbf8e8e20ac064873f0e3e20b4a1295932b2a3a7c1f687e514092e0650b909118ee28225b6ca5d035a27925acca171426279c4e58f4714112ce655a8aab140229bc7a389e496572a344f28f1114dd2c4e7328edb285616b468280e713a52b7e79b89d113da0cf450f4adb94fe4bdc51c4771a4e220ea064c82d1c9e0324ad080c91c9e1d1c39f8adb06be502c3b84adb9ea621c49cd8aad8be2408c3558f2e92cf02a4aa146258caa27d2285c65513b10326054874710561d2c72787490e7e1c7c9fa8625281645ac358896723e64a2c18384d10192142c41d9424938f2ad45468aab25522a624b3d3f50ee21896054837106be4e7c41d89670c4a189c54a89f50db6271a312d2d30c49271e54a89f5225629424b3d27114ed056e226815b088d252eaa78a94926b1dbc6e948f9815223e4ac980a90ff246846c349078b163fd490348f9a75e1fe451948f59da227720fbc1f7146d220e7968f5700f921f69528aab1d7a2a32410d1db147505660ac807c8c933bc4ae983068c4b29ec9f18bb914ed16d60548fd2889305f422445b38faa1f242ee858c8503033c4e1415b8536483a09bcd050f8e2f5a075caa701d629ac09b8143152a056c2e285f90501056e09b8143152a29ec05480eb14d616cc517862102b614dc968415b82b616cc517836b16be04dc0a18a9514f603ac53585db154e062c14045b382b604dc0a18a950b66219c8bb8a588b672a9c2d98823065a0dfc1bb837d13fa29641018b808b671b340ad8aa7225a20942da415b8b6604dc0a18a9501d629ac553815b05033bfc544415b82b6537450b8bf129960dac1be8a2f05aa0a022d9c13714f603ac2ed8a6a85032a9c0758a6b026e29ec0a18a95156a28bc52c89fd1f9e285c1bb8337040601342ed82fd154e1ff40588625028d062e07d836b009a4c649f492f882b704dc0a18a9514f603ac5358aa702b60df40c5864915123e341408701009a26ba140c143152a29ec55a86271269062e51786cd026e050c54a8a7b01d629ac55386491512062c52283ed0501062e0c585b28c93251c24f85c91fa116ce50b813710fa1922140c65511bd062e09b8143152a29ec55a862705d21d54324415b826e02a453d8143152a2ad43138a5902b6062c4168b871489062e4a393d682b7056c50b8947026e29ec0a18a950aea03ac5358aa707ba509c5c480dd01f62a2424f81678cc216ca0adca59026e050c54a8b3914f504de553818b142e056c1408a95026e4dec54f86870fd223d209bc5ff026e28bc55387fd0316285c0b38a59284e208443890df1046080c1bf89fc90432b6c140c167031604dc2ff8a59145e0f9caa78a2f07ce285c19789c682cf04dc517818b142e2a9c3fe85ff06fa0a0455a87e5103e1b340b38701289219264168c78859f034431e859c85030df42ff80eb14d62a9c433927b104a208c5448aad27aa1b3457d415b8bfe03ac5358aa7059e2ad40ad8a95050249ec244d1e515110a061678ab5050204dc5178aa70ffa2d62167c5ff11f20a040c58a170fca04dc51789fd066203ac026890705aa17fc167848906fa1922167c0d1059d19268938a58859f04dc553818b142e0a0416787e501d64dd451789fd142e31e472786b903962caa244d17520b10b3e0c58a17026e28bc55389fd04061ff40b38a592186437a140c5ff225a17fc2cd8d5b0c3e04dc1678ab5166a056c544828115290b3e0c58a170fca059c62c8a588503219c5b6418b8bfe034c2cf80eb026e04240c580d306ee17fc6bc90fd0c92079c03e847b296e01aa0c5c5ff002e00644838d2d231e07ac2938ade8213034c1bb804d2b3a04240c58c41090e43f41408308831744946994109a88e0ddc2ff8d630322241c9288108826f17fc0c5813715b2285a09bc18b0bfe12245448f2f1f6e352c1b5881f01d604dc88388711a9e0b3c0264137928e17fc2448a8901f60dac40f830f16be2f5455a8137148a1f94380800289130ba42ff836b103e1b3455387fb09122d7c55a87e502ce1c045e19448891303ac0c585ff1f6e2a9c535887102b6122221cc0d326bd062e2ff836b103e062c9bd8a95154e03ac21c8a8923ca29aa244d1e51529))) (q (q (ReplayFast.packedGroup 6 0x80c51d89151332273c9db833d19e20c5a588c5fb143a28ec0069476891b207451d865905e6287452087f5147e24544cc86d3093e173c08b85b108a62c42179c81d147628fc1da8a410fea01cc48a899905e621aca568fa916ca27ac61989cf03ee28dc32c8041093e045c64980a78b5616c45ec80a709190bce40e8a3b076a00045248a410fea01cc51f89151332256451a82f30b8a17fc2fd89cf146e012c32c86d3093e045c2d585b108a62f6405380dd01ca07e44d18b2f13d6281438383691c1d0bce1da80011c2a207451d83b5148201cc32c800105e628f42bd8cbd06be1efc7c88a3685e708741da8a4100e620740008a4905e609241af8bab1122234661f8e551b150bce51a8a3f0daa08745028ca111320d0c8368d3b05e520761da800100e617c44688a3d103a4e2c6eb4e1593d637b61b488049baf29243118655146a32f41af80150f7e273c0fb8cfc997b29243118a3f0fc24c4a40eca3f076a01cc520827113d61b5440e42718be21e44138481d943a01cc52087f5147e080c40e86512b4a476240eca41143a080c03985f10fea28fc40e80dd2b4a16fa40ec3b5148201cc50e82030be21fd47aa886b178e207465a832d062d23460398a3f076a29044688a1d197a27ac36a8203193e520a65ec5f11bae09c621094ad07ae09c2468c0730be20ed44688707239923460398a3f076a000452487e114821a1c4f586d51056290c39288d11bda454a468c7250fc236aa1daca4123a629244688a411c262912039ca39028628f465e89cf1c4e188432a8073028628f451c86211c2a389c50e8a410aea28fc1b291dd076a17d451d92a9148a21ac382881a876b2d7c8b883b49c4f32f44e785df1471385665e89cf028628e451e8e15147d31866308a049c2b188432a85df14821fd42ba8687122a26644ac8ecd0cc62e4467c889a997b050c51c8a3d1482385451a91771c4e17e452081431472385450e836b197a29248e98ec30f22062a65eca35000232f2713ca41028628e470a87f5147a28ec3308c4b146e389c50e836b1d861aaa713ca411472050c51e86611c2a2e9451a4e1f8c02502270aca3d147e1a1c1be8e07146e1b4c6258a3b0bf22d7c52491d3001a359c6508b289c0f0df4a47860123a62d7c524431f86fa29044008e070df2523c7ee8bf1146e17fc51d831f1ef2254c51c4e07948229147038143147a384e3fa8ff89c0f29141be8a410bfe1fd43b78c8f1b3a28f2647c82b035d23464138a3c825f381c6eb8a3d1492188c5228a35148204bc51f8c8f11a2281422887e118a628dc22e91e51c6a28ec9288a38825f1c0498794cb025e28da703cdd7147a29046f4c00118e1375e1bf8a41028617fc6eb88271009375e2ff8827001a29246ad91d29b8b09240a14dbd947a29042088c70997b29042088143147a31c632a88dd8fea1aaa468ca4515ea2922456c7df0d2d14562f28c70876b474c52440058b0a050c0028a3c82db161405485750c4216240028a3708da28fc37c926129ba2cec4e7807399fa28d2002c001000a01ca0a7c47111a21582039ca3f14921f8c2ba86230b120bf41748915133220fc41d816d0a2a0ed42089369197900160008a490fc615d4311858905fa161448a89991b7a3e242338a350d224724420888b115a23742ba860f0c1a00140a7807309ed36f651c80a9028628f420886270aea0ba448a8999107e20ec39c83b502da16326ddc6eb17ad36e647e83c702e9363e1a38ae09b0f197c8da4d85995228fa6b7c3671ac717dc0de4d2d9c9e448268bc0d117061acc243847f164334b4035476b95822acc3b589ff0db62aa23b5cd1714fa02a43b5838715662aa436c8a6d164220944158ab71f063d046b18d6d86da2ba2590cab315521dbc9a7876b16422ba41b6835b1cd12c865548aaf0d1e4d3c3b58387143248dc16b882716422a5a6b1c82510562adc7c1934a9a2f2acc68b8d629a5b547c0634d178d9a34b468b8a8a9a5b34b4557882b152e2acc9548aa89aab3c140a9c153015d34b69e286cd1a2f17bc7898ac08ed72acc523882d105e2abc54b876b005a2a2a3b5cd2d148e20b45578829156e2acc68b876b0bde355268bcab31a2e358e53686d915511dae5598a4710522adc4168aaf0ed635565368c2f8e4640923b5cc2f1a5a2acc52388290e9e20a455b882d155e1c8c3b584851e26167c797934f0e0627fc3ca82b314b63384328900f0b7a16ec08184ab158e2d1c0804d178bde20a43668f13268a345a617ca47265620b45578ab319c220bc6174d2d948e20bc4168aaf10522adc55980a91f06315268bc82915662adc4168aaf0e4620bc74f8a969a2b157c55a42058c6e081267cc7e71dc533de3f290e899eb1f9489344d78fb6135a678c7cf2b31339e3fc8fa499bf02a496f4ccd8b0a561a5e9d4a517a52c4e2d28b12997f1f9417a4cb78ba61a0a298c6870a6132662ef92ea98f34b4ca7446e390021b8a636c3431a2925164a2811c8947006c251402d8fee00b2009c7e5002531a63f19150989f549ca904c458fb633c20aec7f71dd503363ef93f880fb033403e415782ae01f20a9c15300f90406080807c8187030c03e40c7818e01f2062c0c500f9036e0ae807c815702ac03e40198032036a0b0c01902c1005e00b8160820b005c0824107802e041a5e9c9f913ba299c5538bd314a9) (ReplayFast.packedGroup 6 0x11b45418f9d1a0a2a6a0d9c2f300b20cb49949531154628040d98a1b27c20d2ca86948f10d629bc58586ed165229fa0d9ca0105e6016499481b31f560cfca86948f021221ac6198a7f1a66399411044eb87fe1004008431fa44638ba0d9d32900b20bcc18f950d036613ac66781f9251913ae5588a8d233e2aaa110caab14de54b41108b48863f523c4358a6f1f6e2aac0a184ea85e70164196932905e6280452e8351066e0d0ca868fab14363b0c555804d14de245c53f814327d20c7a275ca7f1a660c7e5468b3912a50bce02c832d26521fac1798a5306a20cdc1a1950d1f562084761804d1866299454d8e171f8e4fa45788a8285e71fac02c832d26521c9452b8351066e0d0ca868fab10423b0c5529281009a29a417983dd063e245c53c431f8e4a16140a18f7b27d20ea454342f3954a385c86b8e2f03f236c454340598cca1fac246834f26a60c7c7d58665091a1fac1a4882106aa543419693290e3e21ac5a6938b0e0a171429690d71712037402c82f323ce13ac0bd83b7097e1c942f88aa5150e1494534405980d20f1402c881c89d719943f5848d06aa54349948349063e3eac4358b4d0e0a29941968a9b10421c7c2968b8901ba435c9c585c505e6479c0bd83b7097e17c46c584eb15052086a7a8a108a5b0ffc200801107f221ac296938a8ccb0c7c7d5832d26521c7c50089e506920d3c1aa8a1b14ba54344358bcb0cca488c20083f90a5b20744108cb122b64ba425f84270aca16542cb930b0a5920860f891e7165e041c2f881431061207643583c5058e140c64e466593ca28041a78a5d26520d54a86886b0692286c1968665078a448a332c31f1f5628044f283552a1a0d2450d8b8901ba435c994834f14ba21ac81b870514de2f2c2e2832d15560bcc8f3817b076e46dc2f88a8d0a4b362c275c49f112243e42bd8f7a863f0c7c500833d13c90c7e3f5833d09190bce18f87eb091a0cf41aa8f6b05e65432246c9df0e4a276a18fca0113ca0d5419e950d1f560bce86b91e7196109de163806a83ef0edc5bf835907f22f54191819707260a7c0e38277166d065e0fb8197002d07de056819702c1067608b8781222d061e33283eb10b905b60818ac682a31c7c74f412f839625aa039c35f06462cbc0ce8e0280c30674083400582a228e40a18a3d0c4205440a18a3d000a28d409789cf035a28e42ef867f0ca628ec342855500e605b437f8575015201842c4845d207d00160978151028600141b88060800b0544002807302da050c51e8a411e164aa451d412f80e60c7c0b680050f1e01cc51a812f030e4da4502418793d605b40398097143a32ac520400580e605b40a88143147a291432a8005012e3282002c151028628f451c80011492189c0b686550aea273c2ef88ff000a28120b6c151028628f451c862102da291417981f7146a28dc0a88143147a28e45208c4b1476061c097818b8bf2062a0c3c611139d05b60a88143147a28e451b85db030e19540b6418782a228e40a18a3d0002292431381f7030d0bce0fb8a3502a228740a1890083ef01cc0fb8a4502a2050c51e8a39000229243138a370aea02a42ed831f139e164463041f7946e054451c814301b228f20a8c073148212344f5881d02a20d948568983148a0c7c51b89cf03ee157c17985f119e10bce69d8a3682a328d440e807309d6054429286f905e62eaa292c81d06be01cc5208a451b7a20ac41085f1035d0ed60d18d4e82a328d424689eb02a2291452084eb146e1b843b794d882a328142758a37091a27ac0008a49113205442e285ff0be2273c1da8a3a82a300045248899140a01cc37c848d13d628d41a184eb146e207440f836b139e07dc02081ad076a28ec575815118110ed651a81ad068624544cc89590cb219fc31986310cae107c1f583b489d720742468073012e17ec59f84850dfe012427784eb0a8214943d58be4903b12340398a41103a29146738b11198217ec4c184850dfe457469cc4ef09d61504292c52517c9330651a89eb143a0cdc36d8203146e042466089ce962301cc6738371130628dc58889cf103a291424689eb148234e42f88d3b9e8e28ea69cc07319ce0dc44c18a37103a29142af8b1103ee33c65af8c8f1492378c51e4ce780e62f0c520848d13d6287440e8a45140a32ac51a8b11139e1b6c51b882103ee157c2f88b2315d52c4618f80728a232bac2888c08903b12344f58a1d103a281403986f91482080c58885fb130612148ae91ed09d6290c65ec4930d952c4624689eb143a20745028b1110d628d419b8f531482080c3fe8073146e04243708ce70be2460c69c94c4962301cc37c8a41091a27ac50e9023167e28ec51b81091e22273a40ec0730df2290424689eb143a080c3fe881d10d6408c51d8935139e3c4459f8a36926b17fc7ee481d943a28d47a990de891b12345888a3b103a09c4522481d903a0dec2468a41143a1ff449a4b11891a20741bd947a903b12340398701103a2dec51d8b1110d651ea588c0730e022dec5228821148120767448072891b01cc29b91d505e717c451d8659148228dc3c58a4310560bca1dac34515e62fac8fb83e916050c5e604859e85e7479451e407385e6207451d8a3f076a29040398659091a28dc58889eb062e174c4e78e071ea90c5e5208a1d147619643fa8201062e3286a478f54862f)) (q (ReplayFast.packedGroup 6 0x28d49a2946885271b1c14986c281fb0d7487e40d7953a1f8441f408980724d4c41980891f56035c48a4089811203f4410883301ae3dec01c924d26a5022641980d71ef6022444c803926a617142f885f9091a3b048af40fd9066035c7bd8089113212e401c93531e6a108402693e90caa188c6a2848c81af022444c84b900724d4c79a8833028617c407e88fb0b3e1fac02c80b101ae1444386848d035a30d2288cf3511f617c401c845915d50bd62f8836b06be2baa165c5f1103e2eac1b58aea81fb022444c80d7028617c438f81310e2620cc3fa80391bda2eac9d08ca081af050c044889909723cd406b803910663c547d587130fea022444c81430be2385c3f5805904063b945ae831881af1c1c432879101ad0226389849f1066173c0448ee91ef5022632c80891042173c389849f0ff6385c5ff8143049212343c589b9153a1b4c578811705961fac05380411925022638980890da6467c54e408981121c4c24f87fb0b4a12e470b88330a4a1c94477865901fa2c447bd408989721fac6198089006a0bd424685110a4b1c4c70b90d08a2300e49a98bff0e4a075c4dc90ae85eb1fac389883300b200e49a983ab0fca173c21381d70cb20bd43ea8d04811312e46198713093e1fec70b86c680731c4c41980392a1a02242b0852d1042208c33285110b8a17c444c87fb093e149400288891f560d941fc8d770649222638988230cca20cc01c950d0ac214442f888990bfe012c246852d10423cd47888ea30fd607e458d4511904614b44108833007254342b08f3510d61c4c0068b430fd601647d582030ffa222444c8f8d0a21222641980392a1a3cd44358b431f5600343f588230cca1c4c70b8f1e904714b44108833007254342b08f3510d61c4c382948f0bf63894a40848d1f26003444c8fab0fd601643c6c0e7214514b62b088330072543479a83710a5a19942fd91708a5b3cd441980392a1a15842ad889909721a5424685d70a591a564358fb7126a1c1c084452d9e6a20cc01c950d0ac2156c44c80890e261c7c682852d0af612347bd89350bfe04c456c452d8e263cd441980392a1a15842ad8899093e0224085852d115e3eaa2adc5f11acd14b641980392a1a0dc42b080891e6a21ac389871f230a2f2c29683250be2037444c8f930ab5158640e8833007254340a18f7b0aea189c04487131e6a158438286650bb6366472245618e261fd441980392a1a050c7bd881d01123cd4435871f10b21d9c3db85551bc617142ef882306fa1232044c833007254340448143245d022641980392a1a3cd4435871f0caa19647bd88991f1a389481185f1026200f66b38aea80731c4c41980390cca54744b540398e2633c43688fc71e6a407416486cd19ce226441987d900723eac30d8cc104f217dc3b9803d008e0de415b80870106022412b881d00ee26eca2690f310be0fb46308393023602b4297c0c7028d046e2558477215500e6678901d0d9a339c44c87131e6a0d8469d8de71b6254f4410811b09d6469c90a81030071046e246871319e21b4454e8f35203a0b2436f86cd19ce226441984b90fb21fb45a4871f010e14bc2b387bb0aa237cc40e92d70ac206a405d82fd0b66162c7bd869511121e3406e811a8ac31c4c67886d125ae207454e89b109721f645ff8b492afe234c2b081190fda16cc2c5869508e1158625c8b491e6a1e3c5ff871319e21b4454e872d13622c04472856125ae1a126d8c5f7008e516468781b51a963dcc0084d3b8e2633c4368901d0d9a339c44c88011e6a17142ee8f33103a011c80794591a1e3dcc0ca8f2699e3339c44c88330fb23cd44a78bd71b9e01642e285eb103a1c242469095008e208419a8fab201e343ca2c8f73032a0042673c8330ba24afc32c87130da23912660c61b007a4f22314c6291da53286417800498c3290c3928a3e96931ce43958a9c96531fdc7634b118b9e3b12585c005105e35643118f7a946b5474aa4496b8bce4afa23dc0811aca0d845b78f570206040400884af08f62e724a9c66d0cd600423c6c78d0a9e19ac2e148918f723be43c645258a4a0ba441993a10fea1c4e54d87251549149679a8833070e1c1c292889908e63dec0a185f1239a09c2292c6590fee3cd41c394ad2489109e4008f35106614944488fab0e2600341bf8a53084e050c48ad1771ef52246448852506d6109c0a18fc710b219446a58f9c91231fd454d45258b8a17e42ff860102861492389ca9b10663eaca868e170fd63cd47e39323291e30cc89844279e6a2a6c70b85ff16160ecc761886b0d9a1c1c3328fc726462bc422c8a8285e74e8400242218a4615aa0d9c1b3153a1ceca6b41b38e5a1c944964059844206cc3f588912a1a0cfc7d582f300b20cb4994871f122a38bc6678deb038636fc6678e2f1bd6070c18f80fb0e26109c18247139df2515461e8712922b06cc448950d203a226495f88910ba25432480c4810b3d19a633491ce91332a1c3928a82912308840d982f300b24ca4a47886b1f1a19944488109103a050c7bd8627028630a46d480a90b1211b4292489190d63edc0a185c983ee20c2110c1b300b20bcc99487eb10420d2ca86886b065a2c2c40e948f0cca3e348bc81431ef636a431388911506172411048918e4a11b48868a86903b29e43928a748ccb29a43928a648a4b3e7497642218b12) (q (ReplayFast.packedGroup 6 0x5c612d809725a5054e41386ff10522094ae8817107a2054c65886b5060a0dc47a98843103217d434641538dfe4da40f2815300fe085c5d5835f102e46042fa8e02842f1bfc414882526d201244a585f5095638220a9c8290dfe574441281e504ce05c41e893692ba64f4c46282d3080e3d4c34680490dfe17d470484ad042e192c154801101fe054a4a5cf530d1b252c732868c991b20b40024c73835a4fea630c52309cd0ae66869198820f0dc420082b91c06041a15cc371064e460468681c30bf632c42158bc6820f041c9ac42898df21d84890411385121fa439c873b111e224c46182b9075643ac089800898ab20ac7bc4c3581a60a32094c12918112ffe5c380049717574c9e9403d8be200f2245c5f123b216fc0cf848a91df23bc41f481d97fe16145c58c35293603ac04b930f103930d60a18a9897ff03ac5a48143015229fc5398eb314f12e2e32a809726b52d76525917714412d2659f8b49293621c25a8c3751d6d2d2659f898310e20dec02488889623166c22e8f4c82771bfc2428b7b027645d2585c86706e20f24222844d032610bc0dc4ad998aa2a4a329c6530d052afe0588c8c946b0dac1d9410d8cb204324d3cbe1000925de31092fe92d74cec50f48e791ce056c2008502926b189c6b546e7951e1b9c507491594a2188c52e490f86ee245a308cabf0a174af478744698a162a542f88a7311f602a462a84691525142e2e285f10c2229ec17e850b079518462e285f10bea17e4308855f1bc5184652f89d322160bf4504850b81621104462446991f617e42fa850b0b8a27d454a8a630de6157c82288fb0bf217d428585c5152a298c2af86850352184452888330be237844b689f507121174234890f141e20b447f8349134e2cb4002490f91f617c405484f91abd23ee2f881431d8123be1ca88c4913334fc807854d09d63ffa0adc3c902b60c123cdc5f10dfe2baa146c30903da2e34183426d8f261e6c136828d1d61222624286ff0bf634e241ac49f0bae22ba1e7cb63079e20d241cc0d507a244fa41acb6303da20d4185483788fe1ae241acb6303da19145c185990d71208e4f48a212b96287a1e5ca9507962f22410c2251525122e7fb946f0916167a40ed2d30fd71fac50f89e9145628b49e08ce88fd74f5ca0b83e71a065112393c72f0e4d1c969698005000649aa25bca13096e280a278c4f1150d07265018a090392279a389ca2d0dce28ba344c72319d119de3138b8685e3189c178466593b202f45394525928e5122288ca070076000a246cd9b00091166213948127162d94a5686cd0be2385c963845913f227ec4f7822d13e5116621394811c2e1b3401c87e108b22a943518d37107a072c6598a1488b3109ca40938b0be21714435836501ae05eca568b651f261b341b28459150a4a74246885d07ba435c5c48d8b042a070c06e8f091b06002c548448da8b6284a22cc459091a51e4a2d8a0c891b1de488c44598ef24ac2213ca29145a109c4358a2b08b21b4c36a8a2113d217ec73f4427945a109c22cca2b10121442213ca29084e1164516848d1d0228ac288d19f144912365148a210da628aa22fc6230d211166514842706ea280c0d98a1e884f27a436a8a2a81af00e406b8427291e287c761810b06ee2bcc78e442781ae28845148a2d0d1200e451586d3084e287c3bc8af1144a1e440848af31405109e4358f8d045a289206bc5ff00720dac9c5881f1d86385c3668707009a245c06b84270366295452b877915e2116452744278bfe0dac40f86cd1bca284c5788459141906ce01c8af281af292c5798a08807320cc79a85110cca1494a8680d7091a00e47a28faa807320cc292950d01ae123421387e10a22199401c9353036620845c584510fd506ce41985252a1a035c24685110cca180479a870516a1035e41985252a1a1444332803926a61c4c3928fab1e2a0ce4411881d035a117c41094ed0cee035c41b8273075e15645ff8b49036600e49a9871312f2526454e40d78e26156406b46779072107a22fc45f00724d4c39287e5075620fc33b8c789047177c22f472588be1c942ef881c8e4b00e49a985110cca3cd441985252a1a1c1422f85c5175620848bc87130fea475412d8b0a88bf042c28886651e6a20cc292950d0e0a00e49a98725103a17ec0d68823106a194432a8f7b11122eac4108c3b08bd222641985252a1a1c9440e803926a606b441a86551ef63eac4178c7f000920d6288866510661494a868f350e0a00e438987f50cfe20d43118f7b18f217ec8ea8bab04b63282411c03926a606b444c86591db220cc292950d1e6a14443328725103a00e49a9889916fa3eac8ea87050bf62eac41083ab021601243f5871f09da46342a787bb055625da392c8330a4a543401c93530b0a050c7bd862722bd06ce5a4806d00de01c40d946c786e6243a296c3eb1d951496292881d0bba00e49a98525103a317c24685110cca20cc95f8de71ae240741968fab23ea358c44c452580724d4c28886650a5a40743638de7065a0d4c1a3848d104217f429246c78a5a171438986d1153a407440085110cca00e479992850d8e1c361b381bc8d8f00e49a98713106631cc7d5456189564742296c03926a61f6428886651066253c5eb832d00b20d4c1a385c5091a2084292cdc9008e034c8a4911c8a2320cc25c80892a1a) (ReplayFast.packedGroup 6 0x268459486e900ce30dc95946e982be263459480811965022e48b815f131a03d44d08b29065a0c3c67391f30116271495986e9186e26c40f5817481170b244348c23089a4c740db81b50ad6022c58e842c99cf245c187815f131a03d44d08b2905920cb40338c37256627141e488690eae111422691cb263a06d4291842d011530de0af898d0d9a1ba44d8876121cd245e0af898d01ea2684038806f00da014c02780511cea311449646939fa61f021c7c15f131a03d44d086ef1fb10b0e36b89b483b70b0c0ed42358586083c0ed415f82be270411a89a90ba20e3c11ac15f138208d41aa8989067e26541a58991065a01b4037805100e2013c029898f0dbe0874667894b03861a4c4e287d9122d08d6036806f00a201c40278053131e057c4e086df1a0630dc4c88ce700da01bc0288071009e014c4c78091011a057c4e086df046a080c4ca907103960c141ae8ef5131133a61e492e6986f057c4e087df00da01bc0288071009e014c3f7898e95a302a478749179e1e2f5c1a5835119d226423c6c04d0bfe243c0848867179506562ff900f1a9e0654a824413815240d44d2415f80da01bc0288071009e014c4c7815f138a000420989bc88471954a0a415f82be26f4036806f00a201c40278053131e104e36d902e82bf104c4ce886b00da01bc0288071009e014c4c7808f0846264448b815f13421b84835931b08ba3e3401e8989134a02f461b415f80da01bc0288071009e014c4c78705291e47a4a40898902be26a4732878d1329245e4c8806d00de0144038804f00a6263c2e2938b132a0cc43fe8203122e523c8f489891a0226a248bc06d00de0144038804f00a6263c2e2938b132a080c4c88331012202344d086e10469108e209899d1066087448b89a1009a2b44209899d122e16442114917811e024ca4791e9131226a4327c659196d108e036806f00a201c40278053131e24b436a8413133a21ac4d0864f178e171447d8388882708742088cf11322108c196834f13123b0c0268917134a050c4d68225066e26541a78989065a08741ca841319620ea44d4894b0386333a211ccf1132208742118c8b072a0e6c1ee89991abe0f9c4ca4d5f9962231486b8b890386085440b941f053e0e4c417817302c135061af8f649a7711dc2cd4d39933a0eac2114d03929e2712656c7df195933c61d5834308451a4e1968351060a0f244ce45e18bc217b43494ce996522672673c3950792108c4ce4cdf807220ea594c5dd0bce17ac2e889a513422ca44c44cc18b8a3e8c1c4865911f626a2659c9a50c5a0e22656c34b0d2d2ca684a89a895a3176c2f485cf134a262494189a88d2726940698988856b458415a453b952a2ca454444a5a6ce2b420fec69303fa2f6429d84a48a6714cc33f4b3786da2cda636c37f01a643f48c782490b3e52dc93a4c618e5e32b258dc70121911ed61bd886b05921c1c58d8e3d04b2070c3da4c4188ba168a5e7c68715052bbe4c0893d15dd2ec637e91869727121c40a4b8b86f63ada5a6ca51215a289a561c7f5128e4b4c54d90ad14a9252e6678deb1ffd23be2fd8e8e913f11dc6d9859e90bf07ac1ca943a8b2716642c9828c908717bc92882290b3e3cbc024807d00d612ac6304821879e350240ec85522821dc606a8b828ebb12141e785a101aa2e0c5c988548e4f27d4507891b14791c96063859e8c974e3ca124171820e054c438814302e217d45e58571297105c60a184d1020e054c0548f790e4a3e4c3258171016223bc4e347258286134408381530152425c8fd882d0d1b4ca444f869119bd19de41593d48c9749e422b814301522a5455a8627170e00145d8894710b1186686a872f0ee1041e0a981070d9a050c15c927909a215c44e3861912fa24e44de89fd153e2f2454a8aa70e82177c343846f1b0e13741008c1116051866393822f153515c6831875d0caa48fc1e8d0d515210ae61b888671c3e2c2c0adc3c902b60c142818083241d05c655e8f7901e22b0a083c15300fe0dc4695881f0b8a18040a1903d1b5205c408390d705722e220b8cf79157a2c2418e4153805a05c40a983711e16050c2b741538286054c0b8802d015215c453f867715322aac785857506ca0f422b8c153005a13440b8856f1e160d9496993d5015221643ae865515b115be7bc8d108a232f2453d8a952b2e2a221e8ca1b1562392c519417182e200b41e8815301522f3a0b8c02d02e20f4637f83711de215c435a86b303da120c23c91f3171601aa0b8c02d015220b4002938f06ca096c7858f92805b054c01688711fc900b60b883d102a602a42b793d50a2220bc30c86770c96285c5068a0f005a285233bca99156a2a340168ab08c97192c33b8eeb152919de33b8c41274519de33b8a79005a29ca33bc3ab24762082325ca71149e3f3c54046198fee251c01d8619151914469ea8005258614942888d9b0fee1866506923b150d15be41583d102a602a441680052586149428883e10ade134c0018677141d15be3fb8a0d18da27ca1e8c3d127aa1bfc0a9856f25a618643f5942710b50f4637f81530ade0f42203c48309dd0f464168153028602a4002939f1ea60aa4169cec1170d0aa650f906510bd05c69b48153103a025c054882d0e49054e41481530dfe02a4002817110ce2d3410bd2d304b505c60548153000a05c412d87f52605))))) (q (q (q (ReplayFast.packedGroup 6 0x25f44c1898521aa25c2048cba512b9023e3fd8035006e1b34046808f13021b3437c86ff12fa25842e78586811f200408e896d0af600cc01b85d121f102365ec897081170cb45ed40718d9a1acc560406f8e12461a036ca9500022a5a029cc39000901162688d588043013c010889d00890146027802100622c0a027c08f1312024404689a900da01bc0288071009e014c4c7808b1382057c4c6809308a247944d04093811627042ff815f131a02344d4806d00de0144038804f00a6263c049800d23b626f2049c08b1382057c4c689ad1b8a26442ff8093133a04546f68994822b0454049c401011a26a404989890ba60a02049c0910116270400089bd02be26341bf85ff01261b3440f409380da01bc0288071009e014c817898e811f02344d4808f0126193a048c08b1382050c4d6808d134a05d44d4408d811627040af898d011a0dd41bf8991131202444e28b350286104c4d6409182be263404589c1011a0dd44c8832d03ce34e2046c08b1382057c4c6809100e201bc0368053009e01440468b7b166a3a0436687010e0e27144d0892d18c226f2046c08b138226940a189ad0c4208fc04689a0847f022c4e0815f1d0226320f3c1e7138a057c4c6808b13820dec11f89bd0e0e00344358f9b0bea3bb402587b4847f022c4e0806d00de0144038804f00a6263c0af898d21aa26c46608eb683cf057c4c6808b13820dec0008b35104e49ec74089bd134a26b44c48497134105d60498ca4822b271404783e7065e2faa046c08f0126558a045c05100a601b40378071009e022c496808d0da226d2046c05100a601b40378071009e022c49687db03cd022e045815f131a01c4037806d00a6013c0288389137a04544c7808d0e062f940548ae2811b057c4c689a10a2a26440f58389137a01b4037805100e2013c029898f0dae045404690e70d7208fc22e817520d514561c489bd00da01bc0288071009e014c4c7808b1ded045608a89b483cf022c7874115822a26443ef83890d2626f208ac389137a01c4037806d00a6013c02881150d26263a0bac15f131a07ac2f08308822b057c4c68115133a0db40f580a90fb20c243b889c4822b02340fc81e7132a022c3f681151c7e266208ac15f131a07ac045811513721d2472790690aca05d44d285151311045638f8389137a024c4da86d7022915960af898d03d635e44c48389137a0234912916d01aa08fc5c186b7138a12143ec89a10bda37721c4c6e902be263437e856510d227143ec86410e1a26944d48389249226822b2c08b0b9a27143ec870d135215943b08641134a194c48bc5ef2b45190604582b68acb057c4c682c90b9a27143ec89170e1a26a437e808d1df2461c6e887c1102a26ec2b28953209248844d64565985a54ac320898923e617ac2b2491782be263437e808b0ea61f042b486539bde26822e6c15f131a1bf43a89101189202340af898d05923be48c389bb2202205458386530c8241243868c2d135102360af898d011e024c04686590e1a02a43ec87df0fb632dc4e28991136226240f580d315ad02362e689a10bce022c0af898d011a023c4d4891701521f643ef87db138a26444d881eb079e49744c491f115af0f3c2d084871eb60c2a48bc5cd13420e262f383888e1b17441c445cd936a1734374c99d03ce265404583e719151076164841c8b9b194c34989bd01161734440469381162b8a329c15f131a02a43ef87db132226c43818ad68b9b057c4c682c90bce17ac4d08989083b0de46ef41e7883a057c4c681e70b8a17ac2f385d11312268438689a883cf079c2b2c565132110760f389910fbe10741c445658fbe0e2220ec15f131a17442f385dd135226844d28cdd071f03ec8768b33201e15342754389811622020f3c1e70116203c366815f131a0d6c0f3808b11021f6c86489b085870d6c57441e799ba079c2e889a883cf17140af898d06b62ca42f382c28117057c4c6832d011626741a9833b131226540f385c50ba2179c4d482c3837a2682140c08f0126194a0f3c08f0126079c2e689a883cf022c4ce833b132a0d4c4c4832d02be2634038806f00da014c0278051131e079c36e8d631341079e045899d067626541a98989011e024c3418bd703ce02a2045c08b137a0a044e283890586265419a8341132226241c7876f13690b0e0af898d05862f5c3ef87db132226c40f58ce88713057c4c685c50bd6174459485e7131226a44c889a1066a011c4ca8d0f01f6352c57281b5043e15340084281811626f4196815f131a0a044c8834d066a26244ca82c3256617142e885e70bba26a44d089a501f6305c5728047095614ba140c15f131a022c4de8b291e0226c40f5832d25661b347b2408b811626441a68989066a26541c489c505021954200c82713590e260458991066a26541a689890fbe0cb41c4865903ce26a44d2841d0c5a31944cc4389811626441a68989066a2654140cfa302be26342f382810e122682140c15f131a17442f389a91b6226820f3c6510cb22e8a045c9b502be2634196808b13120d044ca81e7138a2ca4400807100de01b4029804f00a20e2431189ad023a43246b9892c83cf0b244e183c910d2308c22684012451022e594815f131a0b24196808b132a1ba44e28ce913860f2414088691846079c0698b1d09d64a2c05485650d251ba60af898d01ea) (ReplayFast.packedGroup 6 0xf2404585f7212a0dbc0f38869099a0c1c94587570ad22154293823f16ce10b4497824383422fa211fc5f7036a04d409284e70b7a12b433941e783ce0f2404585f701ea0dbc4008c2b060a04d4092823f095a30f47b9854309ce1abc387423f83ce0dbc615812507920c140da80f50116425405485f7006619cc2e084ab047d079e07a808b212a0f2405485f700660dbc4148307060a079c121808317d2483c0d08442848719ccab0823f818a0794a9d41e7810e4c749f5407180e23c3a045c0330192022a0dec8012ad1059e0628306822b0a5c7b040c981a617f46538093920247ca045c8011576306202cc0a900b2018e4f986971511016605480631e1e27c43788a7a8067022c6538059067e288c2ee80a90065022e02c833f072a0f241e28a330fb2022c6858b53144d022e02c833f079228cc3ec8395232a20fa019cdcf1b761b343788a29006628ba02cc0f5011627c42ee8058811f3d2c4f54059811e0dbc18380b101ea024c04589f1019220ac4138a0100b24682064c9f1015227d43ce8cc8812703d4047808b06de0c140f6928b172e27f40548af913f1023e045808d81ea0f24500839513e202a4888408b81ea0dbc2fe80d3194e30ac1ca91f3140212043ec913d0b4500de0f685930d7100d619d869680672e5ca0c928a806325d43fa808d0116023c4b48035006225c436986d512c252f44a64031811e25a4046808b006a1b348118965006200cc7f2881b1032258419685c50bf21b844a4894d19b240a44a84035811e25a4046808b006a00dc31b868f0d0e25e44b880c90d921d9c3b7897d0df23d643dc881b1032090c14e85911fca408c35986b5275a25cc38e408d811626043f6808d0f8a02a43ec87df0fb626144a889710eba258436e8636811b02344c040918dba179c959408d8122024c4aa811512920d040464115812625543f68035006e023419a833b067e25444ae894d01ea104c4b8951d17b102360b380351b8225c404989550fda00cc18c8cef07ce02344a840938126258436e811517ad05d61b38c168127024c04789690bee2b942568175129a0d9c87684eb037905d608a8093011e25a4abc832d06a23ffc275895c822b024c04789690fda00d42e2811502ea17744b28d3f090a12ac928872512a246f40018f1312b21b344168c9f12f105d62f38960822b1fb401a80370229024e4a4809318862532049c949012625441a68dc1175a25c42e285ed0bca25841408964812717ac57c8ca9110225f44b88353011b104c4ae408b847e024c4b8808d02ea079c4a8808b1302023c4b48d2912ca17bc8549095079e25244c285eb2a4908fe0468401011626044b085e70b0d0236200808b13021fb401a8037011a022c4c0817512fa21a44c287d90802079c4a88515092e258411f81ed0aca0e2423c8483090a01ac94586492196548a1c4c1e712a208fc0f281ed092e25840ba84130802022c4c0808f071225a22b2c1e712a208fc0f281ed092e25840ba84130802022c4c0808f12d247cc24183899086373c4b2423f892e25840ba81e712a20e2411f4515811626040ba897d10d226143ec84010df651a44b0423f83ce2544045898102ea21a44c287d908020c14196823e892f022c4c0817510d226143ec840128d1104e1b68b550dfa07ac1e388fc880305d40f389510116260436686d70dba1b7c368897d12c225344b881eb06da2d541c4d1f3065f1d4c76f4091812225f2049c08b13021fb401a8037012508fe0458f0f1301079e04589810fbe023c4b481e712ba08fc1a68335069625244aa894d012225f419786cd0dba36c44b0432f811626043f68035006e373c5eb8bd912ca17142f3897112c20a063818f1281231fb4048423f83ce257404589810fbe08fc4be8869130a022c4c08dc112e21f7c4408f0f056e17142f386cd12ca3c4c4b0423f81162b8c4c041e7882205d6045886f02ea20944bc4175806a00dc36541678fde2532045c035011625c40b38e6f12f9059e0b3808b12e221ac4ae87f5006a00dc5ec87f5011e25a401986cd0da61b544b0894d1a560da4602895482cf1fd40458971011e25a401a803712a22f6436986d512c225342fa8ba68117059c0458175130a25443f287f5006a00dc12d80050d9620b44bc41758fea022c4a68035006e00040f3416782ce26140008867105225f44ae8c1312b1059e0b387f50c3e023c4b486230c5a25b44b2958f02e9059e3fa816683cf25f43b78b1482cf023c4b4816712da050c2f881752b1e204c9bd914d208e06ba0bac08f12d217c401a803316f62eac196837112aa30744ae4167811e25a432a816712ca17c40ba8b7b17560dc44aa917712b905d637c80f112f9059e32a81670df21bfc0ba897c82cf1954045894d011e25a4018803329ba25242ef816706e2256c4ae4167811e25a4045894d006a3c2c4b086e11a42327c4be897910d620b44ae8be112b1022e380808b29122542045c08f12d200fc4c287f5011625940a1896d0c4e059c4ae886b06f625f4785865502eb34844b04167807e35644c2408b8e0217c45bd85370115057e85881e916c5023e047896d0af61fec019803702cd023e3fd8033006e023c4c085d1190104564b880938da22f62048c035006e1b5c810408f8cb2050c04787fb006600dc2d885cf0ba625844a48a3512aa0244a47837d104e)) (q (ReplayFast.packedGroup 6 0x2cfc83d8fe514e627645408f79221d1f163fa8a908f8701b454b8829000a000441293d5152656e44fa87c30f8a02a459f8a630de62a4459f8a6319761b0c540849316ee47641b286511e96289a4d4d3d515ed22e60c08b408417128445c820a932f391c24380808d530cf471841d383a61aa438e4949879225224c4c6fb249126060008833015217ec5a2886711e652ec4c0898d132e26a44c449698df225a25b3d5cb15112cde0c884429653185c00248e797c22952123c00106be33a44338b0b048e239a58ac8671f512c4e8ed8a2a9607000441294a8935726ac58985cf13a52c0651987e514052bbe5778e1c8c27184c0054aef9b263022576ca6f0fc22992574cf4b1f923f0a56bc9e50fca272a54eca6f0fca28224fdc5bd165e2e242df81a11a4927160809180938301f440b8e02937b2ff460449bb8a4e3fec24549b995361f845554885910a26d62ff8377186926c66b38ec3009a243a374c981096e1fa437449999332294a4d6c00524de0f844cc49ab8ba62c4a4d4c54715361fa450944a7a9da17ec00084a717e926963398bb682772cd40008889027601224d1c5cf2a51057e381864502bd2656381841b122e057e5c1815e90a7034c5b1885313292686034924e933b29943f48a0893331fa45034997942a1fa454e499586e649624c9c07d0b39264654c87e5141d263e55a87e5142d263650b87e90e1926264fb87e913cd261650787e9151d260651487e914051e8e3d18a0692fb0c0c2d049798b42121c8f947a38f46280a4bac00507c242245f9448d9052123209dc13b111125ce069936292e32c7442a8b63058e1b1240ac0d3287d15aea7c88151b2a15aa496c487125925b66ad837b1306012c776843d22f925a63e38b3b290228344e58a0319122c224b2ca610dc22a124b0c9cd1442287c80c89e892bb20b473b495981a60d742f9828c92ab1bf490647638ec64ba213fc20f04fd254e06a941100d5254632a8fb2929302a41e78948929b33144f5483981520f3c41c49499072215249aca092346284a497c6ef141120e65c1883901511ac635885a08cf71f6436b876f0fea33845eb867b0f250cbe0f5835b065e45b2496c7530d752406567888083bb077459b48fd9952186a470d01d22e522765578a15066a28b244dd1c71bcd225e3fa8b9b064d224e396872b0801223e7be89ff287a28c2445c1e5219d21e607389928463075c65f83b1046121d65488a630d2a173c24f88af13b11f065a481528f6b002425042ff86060bfc12c479d9d6a29da3bfcbcf15091dc638094028e6324d454d470f8a2a1002386ca9f00022a8a378c49708011ba654d8a5313ee32ac508404f809e2bba136c04f1f15044e027826c806300c40278112846300c411840a7809e029a1fbc031009e0fda365c04f27691b26018804f1e2d1276018804f09390bc6018804f05e10b16018804f05891a4e018804f2225194e027957e8c9f013caac4205809e0812325c031009e51d2320c03119f106360278031031900be018804f005d18de0278031132d1846018804f0efd160e018858282d300c40b440258062013c01245ed8062013c39845e1809e26aa2e6c031206516e6018804f1f5d164e02780311f89143e018850e8b0f00c40278ece8acb00c443c40098062002228ac03110e913de018804f15d91286018804f1135125e0278031112d01d6018804f00e9120e027889280af013c02b443f809e223a20cc04f16011006027888a8713013c4d1430d8c960012160c9f913ee43544fe42778cb2293a11fc72305f20cc44fd41e79e9600120aed2c514590516512804f00624264330815d0f162e440c3841911c23fc434386610c4e1afc250846f026b13dc306412daa16406c4fb4061864e018419140cfa846291a046c61f1a91022e38484e48067288c51c95c91e9500ae045909500662b4401591f301ea00cc045909508022e5c04590950056023437880718dbe2a9a015c36f060a00ac034808b212a02a401980f506de200406781f10906059c255845b172e147c03840cf83ca022c84a80a9006603d4a9d402b819e022c2fb85bf026a022c015812d0bee03e43398f73024e2e5209ac0cf0712022a067c08b005604b40f39095015217dc01980f506de200425584ad019e04d40db806b0b7a049446a81e1061904d61b7823e819f0dbc33985b9036a06840a284470886033c13b886c825b1b340459095015200cc787402b900204741b7802b025a47cc04585f70582425401980f50b7604d421f9419080110fe8fe806a880302a4a9d42c18116425405485f7006603d41b78801080108fe11f82c0825b00ac400808b212a02a42fb803301ea0dbc09681350b761006255953b0582047477842c1818a0a5e46a8144825b022c84a80a9006603d45cb953a805720040459095015200cc07a836f0056047409684ab052e022c0db9095015200cc07a836f058247cc035830d03da54ea160c1b5011612b400882c1100204740db9095006603d41b78569060e02a421f87c10ec254ea096c11d0bee10042b484ed025a16fa200c36f23e60c1c2fb81250b7d00ae045813500560e262fb85ba80570dbc019808b03ce00ac09a85f70956184490588d50b7904d6328882f031d00ae4009095015217dc07a836f026a049408e914b005612ac14bc0c5047f3bc4a9d41e7904e) (ReplayFast.packedGroup 6 0x294438380b5153200bc4ec85e314c6356450794dd2b362a022f1c205152a00bc4ec837f1d85081605a8585007e4d4454740b5805e2764400806d08a2298c548803f151e2fdc54085f918c634842498e86805f00bc50786c9153220040368375007e2a3c54880b515023a045319159203d02d605a85a51ef102d654888010d922a64036803f151e00bc50785e306ea02d45408e8114c619c480f40b58d9e1a1c3f389290ae61fec7288cd3209e3e2459e8467016202d405d80e5061208140e58cca8d932a440178a0f0d92298c5d385f51ef200fc54790d5152a52b46938a508d9300bc50785e3007e2a3c49486c9152a52b45288a9112be1cec369868708de06b43fa846d1b0e22942c580bb0802125c1f48bd08d9300fc54788330b0a4d42301ca9512ae2a422f1c5c50bc62e9c53144f9817a00fc5478a51068a0eac3f3858d0faa5082017c0bd007e2a3c0178d1b14c500be38584f9153200bc1bd9076805f294425c803f151e0874494802e89f333ac5408e8106f6133e6ab83ab14a1128e01f8a8f053335ac54a40e987e61dda01fc4a301d200fc528886705321344054886b152a2a644168ad8894703a401f8a510946133c27c843d86e23c2c38094cb009610f43e544f981d200fc52884f90cba0a642518371099e3c2c531886b152a157c002886701522a6449489f50de63f2c36444f9853229cc074803f14a2128c1b884cf1e16298c43384d110d6348454a44cf81d200fc528829910d62a047bc87f7099e041c37f8d0703d647cc42c8f0727a9133e074803f14a23de4433829909a229cc4358a951a42298a251c00501d200fc52888670532134454c8bdf141d0a66074803f14a2219c54c82990e022a443fa84cf105a00142519075141d133e074803f14a221ac4338b4915320a6438089f509f2298a251c0e9007e2944435886716920a64556881310220a3406a89b513b21c045318a95000a128c513876313f620c40348749090e040c35c915303ca187c28e902b03a6194486b83ff2709128e54887f517450a66074803f14a221ac14c85f115590a66074803f14a2219c4358b4914c62a645c5881f13ea0dc41b28991144e1fe4393882d09f104f625181eb16a20a64025813d1ad104be04b85f90a6e01340ca818a807f00fc54a86f9099e04bc4fa8a910f1253745f88a0f06d6180a3c4c411099e00fc54a86f919aa0f74753836b146a2fc453983251a462a0201fc03f0822357407444e18ff2437a267c4cf13b200fc2708a99141e244c54880e9007e138409789f508221fd44c8825b000a20b4549868f0ef221c437c926d0d66298c02085e90dc22bc45408c090ccb03744ad46038fea10445138ea717411386548841101d200fc43886f9035a04bc4fa834f09c2289c75390ff150217c409789f504061fd41a7897b0632001406e882d0b7e32f454944e193ea20041af8bab1de246042e28e0d01ba4e22267c41101d200fc43886f9153202a453984d1216a2e1c50780051522133c301835f1a563de4416878b1525133e09789f513b20d3c20880e9007e21c40d680a914e613442ef8a99216a283c54884e10396298c02086e10c060d7c2674603807e2a645c3800508223a9c5a644e18df210446a08f591d4e4cc2097c12f27ea283a14cc1eb0e020dd412a825905322bf46588788825f04bc539803f216a2a62097c701082204bc1b48b7b15023de45cf8fe9105a2a4c3c58a90825f04bc6ad804b007e2a64270917d141d13864ec8a27161a2254540412f807e2a6422889d909c2283c1a28603144e0b544858cf7025e1992301c4e1141e00fc54c91d5216a29ca270c45113b21c0401f837516a253b469585c509a231ca01fc80100da1044270803f13ea1f0c3018b9b807e000409d802c8f8700043e144e1800213843e1c82527a9138654087f71ce103a640080e914a21f0c3fc83e7152213845dc806c89c31f0c07484e116eb43fc54044e189c22a5437c80e914a21f0c54c881915220f9c81188fb01522e1c0028b4d8ab21f12270c0e914a22a4427087c296831fe45dc4b3f90521c9a3e1c7c3153200040748a51104a4f54414800523362a42591c82915311f0e5138e9513ea03a452888330f862a54591846917962a444c887f50d121f143934b23944e1f0c55647c5905a2a4a3e1ce950df240dc50786f9103203a45288af30e3e0a723cdc4d1107d180eae58a6289f32a4c54a93d50de652d2074c41109f22a545a68b4109f22a5437c881b06fa27642088b4d15223bb44fa880114c603a47889023150113e65488eed13ea20043c7860314c603a47d489d909f20dc45bb8f47150113e64008eed0f1e180c0748fa909f1180e59f815289f31e3c3e28eed100213e454c8603144e2d0c2348aac8c072004776878f13ea276454886db16822ab453180e920461e6c2af857d8bd22c8a27cc8290f861c9a074ca9114c62a5c3e28eed0c0603a45ba8bc70b222a545cd84f9144e15f45d180048afb2a5c2c88a95105220b42be8a9897470fb45df4b9b86e2314453989d90bc636a4540849f21ea3584513460386fa3e3440d8a810df23de4a1c8a9481d3298c54b8eed13ea27640748a811e22289c3018b4281d32a5c77680a90f8a03a45cac25b000903a654b8eed10522a6407490ad08d22d0a074ca6314e627d43708a27105a2a4c3bc80e89683))) (q (q (ReplayFast.packedGroup 6 0x11dc03581bb01a6031c790820f03b6363c52741bb86ce051c88e8235283901ce028880115763c8c56485c500e6069a028c8011e462b2455d85c501a2540c02841a7808e0d9c05a80110422044c035848109de148c2cd407390023c8c564804706ce2aec2e280f70292051c5428f13036a034c5418a4f181a3c82036c8011e462b24023836715761714167811d00e602d40368011024303dc57340b5808e0d9c05a806b012a11dc089820f283a14ba089c25504fa095a05ac4810ac613ba039c21104ae0a6c191406d90022b2408e85c515763c8c167804706ce01b40088c1b037501b62e28ac910023c8c1b3804715760b3c41780f7036a051c52786c7104e02c479088ab151a0d1c67a405186ce3bba01fc3ed1c6100c60fc8cd6805f00bc4fa803f151e01cc0028051141e00c42d4405180a22a5400f8a73005e01b44ec85ff06ee26c2036c03f151e2004028806d15321f8454887f500e6001401789f5125202d45288be10e82080405ccb870cba197c31886330de102d601f8a8f00a22a5454887f5005e27d436a801f14e624a45b2886b0ab62f1c5318a811ef21714020849f014f045c051cc93014d01ce0288a95003e29cc017807316ca00c4507855b076e2a043938a2707f2357a018c01f14e6014454a8b6514c600bc4fa886b1f522764020803f151e1bb4400806d15321f8449481d706921a2c1198237017200c469b8a9081131f846e54073900201440368a99007e2a3c5288073141e0eac416869d152501ce54887c5005e27d401f8a8f0ef251cc8f08a2680a300fc547805107a22a62028c01f14e601cc4338825152602245e385f100a1022601789f5007e1b9a039c02f13ea294401f8a8f1cc2407a00fc01f00e62094400806d000200bc4fa803f151e2a4c9ea8e611162294415c8a6280e7028c00fc03f151e1f9c2c28a9909a20a640398a811ef2161454c84d1003e289c01f8a8f0112283c6ac910f14a22764a478e3b1f4d02260398a810b8e3de42c28da9003e289c5488d05174a298ca588a5080e72a6400f8a27007e2a3c3f3802f13ea24a40398a5115221a1c36a8741040211bc325407395321614268803f151e01cc6fc8a9480e7007c54c802f007e2a3c8f4886b14c63e34548890312be20b4044401f8b0a01cc05a8a990226276401f8a8f0fce00bc4fa812106ca069c8f48a63152211b400f8c6b141d069e01f8de08243161403980b51532044c4ec85df09a200fc54787e714a213e45c38a0f000a00bc4fa803f151e2a4436a94790f89044e017803f151e17e41b58fb517e22a4486a8a950e0a21ac0c540b580e6028c41480b524f6005205ac829000a0d7c400806d016a29441239076816b27640178dd913e9028e01f8a8f0fce00bc54887f5167d01ce4008a811ef21fdc0398a63014601b4670901e814700fc547846d1f4e2a62039cf79150200fc5478a9100e62a6486a8a95233e2e7c3829481152620b47f440738fee00fc54787e7005e000403982b9167d01ce00087f710521aaa028cc83150100be5488801005e01b43b787f500a212345284051805e2004036805114e600fc547837b20ee20943858a930ce2298a017c05109a200ba028c05113b224fc3838a9515220dfc301803f151e370c86a8a81166a2a62028c073152201441ba8e3d01450146548807300a20da48c280a396ee2a543648a8080a300fc4c28a0f151e01cca5d8a6315221b4c34385e9021600bc30f821d1252289c05a8a950abe1e2454080510a2636b422e828f06660b5405182f903521a7c0894051835a157c51383330da61a1c2f4810b1e561ccc28986570d060abc0d381210cb6014205aca91144e1ff4199803f151e01cca5d8a630bd2042c01780010e0e52b454c902314a218c43198a811eee06b463a83e307ca0eb432b8051024101ce3bb80b5141e0dd4301802f0c3e00fc5478a910d0e1b4c2f18a8109462a643f08073037e072c74285a080e72a4405a8a0f021653b402583750c061ddc2f18a81093e1fec01f8a8f0da61f0c38395a700fa081403947c3816a283c55685e3807e178c5474777816a283ca76810b005e187c3bb8a810f132bbc8a94777816a283c51394ed0e4f16947bc90ff10ea2ab2251c8010d9201b205aca91016a2a042518a950d9300fc5478dc314c6180c8ea837b21fe289a251c0b515021fec01f8a8f10d629445868a27173e0da41ee860306461b4c24f820583f22f6205ac02f0c3e2cd42f891531c3a2a6422e80b1152202d454a886b14a237b44858a26816b00fc54787e90e5e314a017ca91005e29cc10294bb14c6128c3648a5106f62ddc05a8a808d9300bc539820529a62764a5d8a63252e128e0178a73040a1c1ca56918520462dd45134205840a283c251800110d6133c54c44a3805e29cc01f8a8f152a128c54c8b3510ce2a047bc8a511bea27641bf86031b862a42251c03f040a261425146039002298c7068e8e840b00bc539803f151e08142f1cb3510ca2a641e88a94840b08140178a7306ea178c383886b08420ecc5288f790b8a33f44ec45e395022a540178a7329da37f45314205805e29cca768a6306ea2ddc71e8a81152202d601f8a8f1b862a52017c02f13b208147558a63016a2a6401f8a8f0bc617e48e086028bc700fc547802f13b208147558a6308da176c3f38ce2840b2a441028a9510d6) (ReplayFast.packedGroup 6 0x940988789071a03862f8886b007a26ec40c40a3804a28cc0188aa315561a1c54690ef004a5354098402582622aac11389e5006200942e285e90ba64e2c6f68a6f151a1c140708bab272225747f54025804a2a340518aab00622a8c2f88131271637b450086d5044e01245b693790e0a2eac16580e1105a157425240e18be204c49c58ded0e0a2eac165882f247d028e0128a8d0be204c49c58ded1402297411389e514de010405186510cca2c7a051c025151a2aac9bc878b10ba2ac409885f1271620b49f8402580622a8c55593790262089c4f289410b4a19640df85fb14de4cb43698117004a2974a568a010082028a012caab00622a8c0df85fb14de1b4c32c81170b4a4cb4113804b26f204c44f28941004a280438380e103f254b2070c3690b4a0184089825503ea48045974025835a1b4c32c834f00820beca64812319260384072816f0712009411941bf844e2794098938b14ba37b4500834f155600c455186d516da19642d2867f0d06187c2aa83e514de4cb40208123037e38b21f2c22700922804555813100622a8c38290f7175611749c893e11de50f8e29a849711c50ea660080048263271c01883a9280617ec09894bb0e1621da098c03102624e444178fea826320ac01883a928062a8c55a8aab0d9e4dfc3af85fb175604c441786130b350ea625c8aab00624c842f883a9116e1c446a943a989722aac9908227156a00c455187890c723e1424542278062089c49f8707116e271a14ccbc51a95089e14c82cb105e089a165c03127223faa113c22706d628d42ff82cb1a962b9407d8fff059b15341938077834201da165c02f15562a3459c857b05963e4453742cb8e0a4aa455a4299844e0dac018824901a610e473681c3199e435c54683dd22cd089e5008031154628cc5558203044e3ea44358e6f1569089e113803105320424382933e853328cc3fc94fe844f28cc2ff94130766515c196837714360b541138b711519089e1d9837714661fe401893912826096c5249457075220bc54c4031844e0a640188a8d254a29743fb882f134d089e0178031151a15ec1138a6f0b9e382c55542998062089c5558299264242b4a56886b1466280440d837d16550a6601886f910f900c614c8a0100621be41138a6f15561b8416585f917e23f741b58a5d14663f6c8bb8ab110562a62165c0310df22794165886b1676408c50d8a7f02861344467801e859727945558a5d04ae0b2c415882f24a50b2e01886f9044e29bc2f4829914020b341658c0901ba5322166d23f07c50a6601886f90f2252b44f28a5d04ae0da45bd8a7f0286134491f8d2684af0e342f892cc8063089c5378ab5006229fc0a182cc80632ad41138a6f0be20a645c58a010de6013468a83e5006211dc4f2857d22a6187c8158257247d11de7c6837d135e5092018c82d26fe00c494643e5956a089c53785f105322e2c50086f316f60d941b8830d105a4dfa14cc5f1156a089c5378a5d10e2206438090410531089e11385f508da1bfc69583e5012e0d7c4f28a1b178629fc23b845d0866134464c44779786089c2fa846d0dfe0f9404b8b6d1a56477c82a81430aaa134491f868087cb089c2fa846d0719089e54687f708ee089c8568db4844f11dc04b89e5151a2db42e983e50bf6050c11343e588ee025c4f28a8d0dfe2eac50d8f13028629fc1f28cea88ef2a343fb847708a24da4a4d94fe88ef28cc54689e501ce421423685fb00b511b628c8b8b0f810f9630f84c909a10f8e2688d2714fd0f4630091c4875b1ff43678bdd1d3214c42b288d885f3070c10a4299ab96280202ccacf00b10a3e3a99494850b01ac8f98181060d014e02981431ef1014e62a828f0536014c142886b16ca38f42c8829918664a747ed8458850b014c62a829b106619447bc91eb169220bc1b88237103e3bc4ad09121050a01f42ca85970cce2b7474b861d2602021425a428586e24f4c18482850d61014e7bc8c8918aa0a3c14d82f9295a4a6c391882f00a50be66508c890fca3e4c12d42b989c6168a14dc29b1ef102de05b80bf0e1d0a6e14d882b051d0a6e13b882f05350abe29f871c853700141f093c2853319644f9428f8cb22a1a12bc651046f20bc005423594b20cec517420586de546a0f0c4af1cf9051e06388d5028d076e6a1940e80c7034403141bf816231020ddc6451639024e384856909dd018e1bc95a880a317444008f2315762b242e2805100c63c848c7802b01a6167c2428a83263e01ce023837312de1b1a031ca25066a018c541916300db1b4454240638fbe3c4c38186fb00c501464008abb1e462b242e2805100e63c8403680930df63c4a049c9f325122a0a036ca8900a227cc0368a4f06a220045648abb1e4601cc4568f2080e717148c790e1186a034c87e935f1cda167c0c181e1090201aa036c80115763c8c56485c500da3c8465380d3012501b60368a8300a24a244f9406d90023c8c1b18a8900a227cc55d85c5186a32b4790405180a2200455d85c50b3e014456480730e062a0c3848a89150a1b340368a8110022aec79185c50fda034c79081bf0376007454641bb808e0d9c2cd8b63037608d439241bb951206ec4128a870ed235343c984930aaa3ca20dfca89228a293a0ddca890e422f32028cac900e61c245448703150601444008f23008e0d9c55d85c50902)) (q (ReplayFast.packedGroup 6 0x3d3c751882d2212082452b83f5107e004c0b44257905e09c2113c8331bda29543fa865504ad089652591e5149d084e52c8833003e293452a87e50fea115c4388b491496157c8ed86d9149e408c380800313da0014109882d0fd5084e5bb85f11f7215f417a41a987d615620ccc3e709c1027604e831482e3006446a41459442299c9d58a68826b007454d410f803a2a9a04bc0971495038e4eb809714c1028e31687e319bd007e31680e30146007c3fa810f026a492c52a4135803e1fd42c280e30146050c54886550c5a043c52a8f93026a04bc0a24135803e1fd42c280e30146050c54886550c5a043c52a8f9306be1f3454d813517e2051669389dc826b1c146ba8a66821f1fd43e6938b290242b42e2870515363664533401f8146038c31687e3003e42b4a5682fb0b0a028c071801f028600bc32a938b0b8a52b443583650c5a19fc0d187dd021e0be45bc90d6821f16140718143005e1104658401f81c620cc2c2801f021e00bc09a835f028a17142ed85df1bda2eec4e9818b1851051632a862d10ba19fc20b8224827b21644168de481cb045c07241358c5a007c087802f0caa21741ee8d5901c618b4087802f0caa349c18789cb1e3a3ffc1928d231419043e31687e3105e2ffa00fc585003e15d407188330c5a1f8c41f8395021e281c1af8307016216342e285db1776292a087c62d0fc620ec2c2883f04e619542ba89190146038c885839f1daa0dac7618a4b0bb618d433f818504d9028e0518053021e3e4c6888859212241cc646410f8146014c41985850c5a050c017810f02e204d45358489154d04d67c988590ede528a087c0e306be2c6c0518833157a038c9cd83dd1d41028e07188330b0a18b405182e906be050c0178655021a1d547408005021e500c9c385db1822237c1f783f11a4219fc45e849712722f2454f81a908021cec4af410f9d2a10f409e410d82860d7c419817108d201345d58bcb0e2221c44d78c51097e07b435686af0b920d7c4e28817105a0784275867321ae16ec08781d28147043407188330c5a1f8c41f80a320f221c449b8005228e544a095c1990009028e4198585028600bc05181531b42442c81e40a38b0a050c01780a3025629aa086c0e30b0a0da4740810d028600bc09584b3141104ae2c28143005e19543168d2107950436419862d0fc603ac2fc88db0c32084c53290631a41038e2c280e3003f050c00f40e38caa15d43058135021a161431687e325a621640a2858908ba089c8f68c790b2204c41be80e30f1604aa113d2d3282a20b40c741458b0a176c61494e716ba299c7c6876f10d629aa09ac10d0c5a089c0a2802f25a60e2432a88590c5a1f8c09a8655270e1dbc4bb41358c5a195442c838d0e2e3b345c885750fc621ac1d28a651536176c31a8c110b1213dc23088a302690e967668655172215d42c28e35123a299c3438c11094219046148f8d29cd0e368d48e351f8d0e265108e351451089e0868227028a007a113c62d0caa517471a8b5c828b16140a1410d8b0a050c969802f0caa04347338005044e18b43f182ca821b089c08681450e0a4b4c31687e316760bee12d8005059720b466f4227821a05143828585028600bc41992d3044e11b443586550fc621643b381511a6a1eda12bc1871e9d08ce5018d59143d089e2c2814303eb00bc32a92d31e9e19540c3c82d18f105162c28143005e1954969883302a605c46d0814501d603c43f18730828b20cc2ba862d11fe40f2086c145044e061c11381f5021a08cc416862d0b0a20cc3464233844e39940fa882f005e1954385862d001a0b2443585c5181636ba0c3c451030d089e96981f5105e00bc32a81450e16089c9b5837b1a55089e2fa800d0f2215d431690b52aed07d60029073028b16140a1814483df28bc6b58a28828b0434385802f0caa0514a56837b1a56399442c93d5105a19540028f4b145e00745144145805e114431681450caa272c6938a06828b00bc228810d0e162d5c96985c50bea05144e88a1f10f2293a0a2d2d30b0a1fc48bb8575028a28a2086c5850c5a4c3c08694ad03de07d40a1802f0caa45dc69389cc83eb52b42c289d1143e281c2ef814304ca36a40298b09149d07be2c2862d086600bc2ba90b5073d061e3168053030d043698788330c5a04344388fe51d5a014c3d181879ab23972086d30f0e1620cc208846d0b8a17d4029810d030e39d40c7410d8b0a050c732810d0a21061e4e58a0d221e280a086c62d0fc6061c4e6810d1449061e3168187017a02fc4eb8c7d1d9a2e443ba81bf8a1e19fa0c3c62d0fc6061c66989d6830f18b4483416f970e3232098c86b20a1044e1d285928147189c32a8e132945016e4e68a2122aa28aa018d5c70649009601280a302261c140188a8d0262286c59d805b173e03741ee8b8928ad04c60128a7f00622a340a1923f09a200bc2ba80a3022607bca478a5d174a28cc02d8b9f06d645fa091c3dd06d20c92018c025028629fc017857500622a8c555868726f202a43eb8131004a050c2688a7f005e15d40914131814617d4089870514362eac6b382568247028c0898705004a07bc16a83d11465044e0128143138d03960c38b9109ed028e0128a7f14de176c0128a7f028600bc2ba8031154629bc2688d98804b028c01281310bf62d941c640a3806229bc05182270be2) (q (ReplayFast.packedGroup 6 0x73c5108001145e10cc51582330f1207ba119c001145e10cc0e789cd0c3e18ec0ffc2532055016e515805b295a07fc51781efa3b6289202dc37f039e07bc02d94ed0bf6280c1198169146508ce5818a2480b7073c4e681ef144a174c3d08a1f035a288402d800116b628ba02dc1ef144a016c5198623005e2e7c4178f5283df016c30f837f039e2cd41fa878880b707bc119805b059e28cc1bf826510ca28a41e88a2e87eb0dfc2f88a33039e53b40b48a02859f073c4e6844103df07bc1bf81cf06f607fc47787a1135628920f7c37f039e27340f7837b295a23bc5178a2103fe1e8481541ff86f60dfc2f882cf16f507be02d8a3306fe07fc02987c70466099443281ee8467016c1198a3283ff287c02d8a3306fe073c4e681ff0bd22884a7694e083ff073c1fa89cc80b70dfc59a805b104e07fa02dc37f166a1e84228837f166a28940e7837b11de016a228c1cf139a0dfc59a8441944a174c3d083f599fa287a1bfca230286289c00f837f14660004515882918e10dfe511801f14660dec83b870b14421c1c5178701145228ac220837e859f1c1c380837b16be0c720e7c4330bfe11441678813039e280c1fa8a1f16be21ac23087010639118621981cf14060fd450f8451059e204c2ff8b5f14664b4c83a8005105a114416788130866073c50183f5143e21ac2ff8b5f063a260c5108a2f14661b346178a2c839f0b3c2198249136a289c51481cf02121c142538a2f003a28ca0e7c433136a28a40698451059e1b342ff8707145e28ac343918f0b3e214c22e81cf14650fd622882cf102610cc1fa87010e0e23bc5148a2f144228ac1e88a3308832cd46e18a2487eb104422882cf102610cc1fa89830df228bc515876f10450fd617483f514662bcc2208faa859f10cc2ff82cf103d114621985ff1f52233440c8a1f14061144510870520f628bc5148af5146620a421985ff08a2288483d88cd29a63ea44b58a1c88a310cc7d494d308a228cc0008a2f097220949ea882288a310cc2ff88cd1406534c4f48fa9143e206451584510df228bc3448a2d1d5e3232228c4330bfe206446694d309721c4406b883308834b4c9d08c8c8867288c00f8a33000228bc0a18417a56e289a1f5c82714650dfe511801f1466000451781430dca1602167c37706fe28cc58083eb059e187c1be8a1f06ee316450143eb86ee280c1be8a1f06fe28cc51383ab16022d4a1bfc3eb06ee280c1bf83f593d2000451488250e250fae2ff8819108a345c2ce42cf8bfe20641be82cf0b3a166c413887107d642943b0848716410fae51480011466007c51185ff1fba0ecc1bb83eb144e188c11943eb800228cc00f8a230d3220ac21343e58e0e24fa1e8c69910661e3c18e43bd94562be447e8413145d0e962438820873f4e4cabe438d882226d41c6814314ee2a4400f8655155620a45f08a40871b3e4c09792d287130cec1f3867917490c562f5919d0bce27746b78a6685f717145c642f585aa42e203ac075118509c66d585a2816b02d4a2c801084af0de477e411d84ae21249ea80011f9a21a43b3811d04e2461a08ed3d500023f3412b82f50ece212408e934f05f60c546f287df000620a4806431586de0a1465384cc85f74f540008fcd04ae1d9c42488690c86148c0548ee70f6e17747e942f590924f540008fcd0ece0f2458383bd1bca148c80693570592033212bc2f50ef2095a17ad3d5218e00047e6886905ea512c17d8b0700d621543a88fc7251240c450942fba7aa00047e688690eae21541e483bd1bca033480642f5a7aa00047e688690ece0bd212bd3d500023f34434876704ae512c17ac2c906f2472c58387571d7e09c603786fd235231147e34257a7aa00047e6934f10d2087412b875710aa0f241de8de5201a1f7c0014257a18e21a4583806b10aa1d447e3928920622852113c4430f5a111a08ec869023a550431f41b390ba21642088d7f1ab2188c12b41879ab208220b4c8330412007c6f68227036605a40298c3b0f1105a69698169030e0012113c143217906ce419870b103221c46f692d3041206cc0298169000a2f0c416880d084d06ce419870b103221c46f6820904e220b492481b2842707a48584209803e20cc5268a550426048c1138a4f05ea08242288271117e0bea104c01f149a048c1098705044e293c52a82f52492294c50f89ed0daa082217dc2e9003e293438282f5249220cc3df838104e220b43f28cde85eb007c52687f5106617ec3f282e91bda096c002882d117e1f945e18cde84e718c4395883a844f007c526883302461efc52a87f50bf619640b4822706d627442e9830f000a196452a87f5022e2e4442e83f7105e24546c34227803e293409185fb14aa1fd432c8169000a20b4a72416990661f94174838704b637b47a7412394aa007c52687e505d2292c0b485c50be2014c527803b093e089c002825b0b623d5442e80dd0245089e1138257905e00ba113c01f149a05a42f88a4f1496479452a416982d21f9452a87f500060014113802f105a2954add8a56844f05a43f28a550fea000c65042098fca29543fa8003000a20b4a5f41699496084c00f8a4d14aa20cc383893f1bda274450f81690c3e1e240298835149d05a6113802f106637b400f8a4d143e0b5452582130e0e24fc4e885e914aa1fd417483d712321f9412b8053149e) (ReplayFast.packedGroup 6 0x260e88008808b20cc0ae804514a105765488253153220a41e88a8f02ba00bc6228a9682bb05745498253104a2a621c7c05115f10576531802f152e0f4454786d1084e00bc54b815d141e1f7c2248ed11e1e276419a834b071e289a224d19f1501109e1e88a8f005e2a5c368815d141e1f7c6fd8a7287a30f445398253153205745078a3d005e2a5c3ef87ed04b6109c5318703104a373c36b8a9510d21d4416484cd00de22445f182a7160e01ac2248854884f00bc54b83d114e61b746e743d182ba0f44531802f152e283c1fec7df07010f4651e8253153200bc54b815d141e1f7c3f683d106fe2be433a8a9487a3057c12d437f805e2a5c2f380510836298a149d56111a9094e129848b14e5094e0178091056e2a5a0f8c3b706160c1c1b681f082bb0ff40ae901e83ef02a45eb415d894a00bc54b815d00a207dc0ae8293144e2a041e4802f152e38042308252852705745408293180228f2149c427164505761e8845106fe0a4c43484bf07a20c3c0ae802f17ae2a5a1e8c3d1052505760178a970bce17ac0ae4293894a2a541bf845107920a4c25943fd87fa2a6225fc02f152e1f6c4a48a8e896700bc54b8e23101e45945398341151e0f3c92e89d887fb1294213437f805e2a5c3f683fd03f20dfc24984b315220f4499244b386fe124c0178a970fda2a549348a9089470d647178b6f0886040c281437f944e1294251802f152e34fc1bf44a5805e2a5c54883d10dae2a521feca2707fa129454a83d1805e2a5c54886d10dbe0f4454744a5944e333c251c46113b10ff666789d90f1e0ff4230c02f152e17ac1808bd7101e3b4454c87db06aa283c2308ce8891b0d64191438f871e27d2245c091005e2a5c6f3894f0b8a179c36686d114c63c4c547447780a232a20fbc02f03ee2a5a234d069090e25f435c4461951e07ac4fa40cb9a76032a109c703042511462138a98870b031c03e8384888302440178a9708671f6420b8f0e83ef07dc54c43fd952a00bc54b86d715210fee1fd83fc884f00bc54b87d901223c3a20bc02f152e1b7c54843f585920db422243eb8e7210621e8c41313e90c060178a9703ef02446f34191905a07da0b7c35909d6110c2818191234d04865c28992812302440178a97024227d41aa8351067e289c0b78a8f0dd60dfc4fa802f152e2a3c3758a5113b21f640698439271a070c667805117ad05be0178a97024227d41aa89d901220cb43ec816f072a0f441808a7287a31f64888416f812200bc54b812113ea0cfc513835114a20d544ec832d0fb220cc1498307060a03f405881e514e6252c6664121805e024454b87d9024229cc0b78a8f07a2289c19d834107d629444ec8a6303d600bc54b85dd1c4636043668db915290f46048816f151e048441984d103d650ec1ca802f152e1f6441f416f805e2a5c0b783d087d700bc54b833b0682294407a89d887a300bc54b812106ff373c5394121805e024454b812114c60f44513834113b220541bf43d18242298c0178a970fb20f446c08a9487a302440178a970242298c4aa837f988a2a3a090c091005e2a5c05a89d90bd60d0451382c3151e2a44368802f25662a5a05ac0f500e717f403991b0812300bc54b8a0f068e0d2c19a834d13ea27641bf8a2714a202442fe8063024202d454a81a70e062a4486a8a8e834f17f40318121034d02d62fe8709016904860da812081232a440178a970122298a1c0c5e718290dfe0178a97069a276419a8a27069627d41a38a5114e60dfc0178a970fb217746e786cd15222be436e8a951b62298a1bfca911b522a04539802f152e1f6441984d107022a4c347837e870300bc54b8a810b961f647d38ca917ae2be422e8a8f0d9a125454a437f8fda1f5c17684c6860300bc54b8c350b8a17f45eb86f514c50bde0288de6859f0dcc381955e852700bc54b85dd0bd6094e5398ca713b1082e0178a970bce298c0178a9700a217ac6b789d883ff4fdc53941ef870e00bc54b8a3d072e0d1c3ef88811e1e4fdc2e285e714e6298c16b802f152e1f7c17b80b10716073e547816f8da22a420aeca6300562762070c0511101032e2cd859d0902032c03540b98d0e2f64149820a80b7016c5198001145e105c02d83ea814f03843c4405b82ba10cc51588331b1a109c51487e125a6016c4f48911014e28845b28a1f0e82080464680b917c1029e0ae8433145620cc6c6842714521f84969805b13d2073c4e689110972029c512878901c2187c0b78a1e814f17a402086d5093e1964053415d886628ac02d89e9039e27345e18a210dc207bc512849f0bae07fc50191db266a38b422e91ed02b907fe0e7805b08662f0c51089cd03de28942eb8a2b093e27a4370804103fe28bc37c8b3b0f42287c56f81ad0cfe2d2c55f8e2c83ff07bc5898a2483df4b4c51582530df228bc3b781ef105a374c21981ef11f2094c16786f9145e073c5e187890c3e28844e68371006e45340ff41ef84a61be40f78a3308662f0c93b42cf83de094c37c843300b62f0c4f48a2b14421b84186882d101228b2129c433039e016c0f78bc30f12187c2f88a2125a6273440c8b7b04a62c041c0825b10d60014517882f03fd094e21981cf1786094c60480dd16f60cb41b881cf00b610cc5e1896084a72dec2f88aeb0b3e0c0435b41ef8866073c02d804903de08ce000888883df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e42814099905a01e404c80a72646029c03c805b01ca29548bb83b881cb039441681052896029c07f807925a6016c3bc820314ae511419b83191f92514a082c0a701fe20b4072810502e6295c14489ec82e701e49698bf900b50416053807925a6505c42d40a781fe108c43580a681ff20b404c84230002009400f807901ca385c02d8ee714ee27c4a558a74814f108c712809900f23e3405340e581320394416884b082e00ba072c0ff01ca20b42f8807900b652b42108de525a61ea442d40ff81ca2cd401285f101fe52b41f2816881ff0264416884b005e039459a80250fca0bea056c6e1193d026604c8388815729dc9799226813317c4055801b08fe42947978099136a356c80486f901fe20a405640ff80d2085444240ad936a187c41680250c9a06bc1be80fe813317c4055847f0b3e01e4417809920063d743394099815611fc2f88f2f0b3e36cc4178829214a006c41680830812026458f819b01590266041882f1e5e20a42cf882d00f20264056c64d1342085413186b906060e4a055c079015a2f0c0558265021205cc0828085033e12c48ec41738be226fa055c0ad178617c403c80ab15d630244de8104815702b405581e304be20bc5e185f100f2356c10c8087010612c433985ba815702ac056882f005e20a4012807925a62f0c2f8882d00b601ac24381c7042a1ae42cd8aeb01621acc0e581df0c3e1be4075895105aa1f9411f883a81ff01e40c384b6815702b4417802f1052009403c92d3178602ac2f8882d1e5e30244de81051ab652dc068804d0b3a05f44d2814b06fa23a41c981c501fe1c7c35a86f90fd603aa07fc07925a620b44a88af3041102b605585f1105a01e4056941f01fe0e2c2cf859d02e6019431e8183134a021c131839307ba10340cb902308622dea0cbc07925a620b437c93d682e702b4a0f882f0be220a498440ad8be22c7c2df854d178612c2055c5f102e602ac056838b062d05ce0b9882f032e005c0cd8b1e88470ee420bc07900b61fe44168422877320bc0174391905a0094029941485f700e474f42cb905e00bc03c917700b50a7e3108a4c842b14ac29441ff8a56147438e41c78be253c203cc82f00f106464f98b6714c101e603c8829004904f655393d51cd62a9206bc1ff004901e61c480d706ca0fe48d68bd5032204f40988983105a01e40e3829f042a17c40818aeb090e46bc1c9801702e705cc0bb8e1c853f24dc10ac0531a2101e606b8365071204f44c1813117aa03748d6882d059652940fc819107f220cc14f8215010e020c03c85ff126e507425a847f214a116c28e8f3080f300bc03c85f1134a2baa03cc0dd00f2344c701839305de507c1dc82fa8597260c419802f1ab63adc2e285f121820bbc0298a8923f240ac530429f853e0e44131821500ca4ef46ad9102827b035c0c89179005e188c16540d7871204f441980d70ae221c47db882d082d035e09e802f07120c3c41680d70caa105e21987f51536105c5524433805e20cc3118859030e3f1c6f2841706be48144ef87bf0cfe17a48d4441788be00ba144c6d5101104f64168833071204f45a488711d2a52940d98aa7154a30bc53341b3805e1954a68413d871204f437c956c827b00bc32a86230df20e240d9895506d22dec7c9813d1ab2048a0d9c02f0caa188c1c486f9146a1e3c34c81b30be20a243fa8ac313ba351453342898df22eac01786550c46061c09e41b387121be451a81b306be3bc48c089c1060e0f0414441b39f2600bc32a813d0366048a1c4c82d105220bc012801f06ff29e401795bb14ed0c062ba86551a42527450440e590520392105c6211a420bbc53040e5804a007c11e882f09a2082c53a8921149a00bc0548a772b92022441f8841075e10643fa80e48417009400f823d149a20bc054879b003e0e541d5928f141507fe7c98001282907be0028a46839f13d4279870e82bb25344f640cb96c6032a048c3271a1a4602022c419234900be0178091152500be0f78a0f039e2a64022815d14a20eac0178a970e2e50bc0ff861f07120dfc5138a8f1ef6082c87289f483ff07bc50781cf153205742674091812220b451e41cf83de283c0178a9702ba29441a387df27ee30844408f0f14e62a042f3841714c627d44ca81ce83df00bc54b815d14a207bc4ec85eb06a60c04440880f08922a620f7c091147a20a40f7409d814202720f7c02f152e057452881ef144e07fcaad8a7283ff05740f78ea7153233540488a3d24ba4944293906912e611044fa41ef805e2a5c0ae8a5103de27d41a881ff08662a620ffc35d012228f422893d102ba29440178a9703de27d41a883a503fd11460f789f502ba2944017848b152d07be25981eb08a102460178a9702ba29440f78a0f01220cec1a88353144e27d44ec84a5096735e4054815d041600bc54b8bd70d9a545c228c15d041600bc2288a96894b0574528802f152e07bc507820b03d611465478ca9152102460488a9902ba29440178a9703de283c22885dd0bce17ac5398a6313b202d48d889f5079e122e8a18a8e88c30d747ad8c9b2b6111460178a971102024454c815d14a200bc54b81ef141e203c224c02f152e1f6c54788390d9a105c87389f4884f0f843f6867917c102460ae8a5107c200bc54b87ed01220e6c878885c871717bc1c543d18bfa0e2a129c4ad0021) (ReplayFast.packedGroup 6 0x50c01780a9025200b4075810b00f200140558a6714be29a43ff81450316038c61486592526037410540ab82121c4436680ff028600bc09493d5005a03ac06c8173027a062c02d940d015505ce1c6802c827b03fc0a1802d01d6490406c8109005e04a49ea8c4b03210426380812901fe050c01793d5045903fe016890f0bfe013411d8c6c805b00b407f8375021204f40aac19702a904f608480ff00f20014000842110ca009447d819e821304a403c8f930536491207fc13d004a00b407f80e500a604a403c8f93248903fe09e8025003e00b4094807927aa529497e887101fe17c45e5898700b503fe084813d10e201e409480ff06be06cc81b88d100150426016812902124a6209ec12900024f54413802d04721fd40848f92805b04f40e4802d06be260c0a181730002054a0e4c13d0dfe0dd4a768ead16aa07ac0a1885102e500b609e802d00022f0c0e4402d809204f40e68233005907365a4802c827b04a403c8005039a295454d89dd03c6016c7f7833903ea27e409e800118de00920fac079000a0b741ba8e8122122a120f1c1cd13ba29541af81e329da3a040a18a77253a00bc3108d2683c72a6c52a812900f200140f18025137200e48dd41e382522a9452a800127aa531a0e6c07903c600bc0e6801f1bd200920f1c079000a050c41394ed0bf61efc196835f00b63d4c33780fe839b182c0e681e303ea17ec5d5870500f231c20fac12914f2293453a89f102e600049ea8e6b14f5078e0e6835f0c1604a4a768e8114f23e1c3c541cd8c1607d20e4c0250412007c9704155828600bc0aa865529ce188414f89d514f606b40e44155828600bc32a8079000a055446e938682ab29dc0aa8a4c825304a40a1882502e702a403c81e3000904a611281cd02e653b407f81cd0bf653b40b98079000a089402d8adf025108960e6835f104a1efa0e6c825044a097c03c81730be22ddc5e5837501ca3d4c0e682a884bf05cc438825f044a065c0724225804a014c7c98079000a239c415802f198a089207fc0791ea62b7c07f425f80f20cb41ba835f01ca3d4c07f423f81a617fc1bb83b3121e01e427190fd0612414c2d141fb8caa1aaa0b9c07902e63714017865503f63d5211dd4d310a6247a0c1c183005d07ee6e2802f00f2001400a823b0152060c00081e283073e4c32a8079165105ce0c1882b104a01e4002802502e613440cfc01f03f5060e0cf8079030600940298f54830701e40c1419f80f20ddc6998015033e21c40c1c1830286146c01742399b3a00ba116c079000a088c4d94219904e00ba0e6c02500b601e4002839b18fe27240e68c248413009400f8079000a506c56d41fb815251f20f1c02509a2007ca3e41c98d0619fc3108d08838b014c11c8024833f000407285f51775066e73689c12301065e59a85f11009061e1f0939a83071e344da84a682e728d42ff8079121e034c21c804d118a414c15c415d81ca0cb420a812f03161c441d940d9949a050c06c802e821303940268aa7021205cc0ae8a1282e727e452a8079000a0e5c1a18fbf1b8e0ed44ee415d8212299c4fc8a5501ca01349f4835f13ba2f4c1a781ad0bd20104642410993f2295403c80051fde039455382b31d5e39cc50989dd071a1c44a6e40e5809a01e40028001004a007c08486f901ca295453b8b7b25ba057402d80990c3e356463f8a13250627720aec01f14ee17c403c812f175648f2072c0e502120004012815d0df22dec1048183140d03960848001004a057437c8173146a03920b9c079000a0424000802502ba1be45bd832d02e643144e44173800200940ae81090df201e400287f516f605cc0be818386be0396072805a82fb2b5c12d415d803e01e40ae800482130004012801f00f20014084815d815229340a182d282130004012804d02124a0c0ae8a5513f227740b9c079121a00120aec001009a04249418c3300f2001401287f510124efc415802f02e6198c3fa8079000a331432a815d1232292c4e8885d0bd2402c26e87410b2505ce529906317c104a616e8c028213000403c939102123d9c5094109800200940268079000a048c9d083e10fea4b4c0ca923c81ff01e4002805b05ba40e47e1904d2859039e4a3898f2891039600087fd061e01e400280e5065a2b7c5bd81090df24e82072c5f100f200141f6866e816717c45bb9023225e0dd404c870113762baa04cc5f10b3a454c094878880f301e402d882d013205cc0728829004a007c21180b314e22a144f98b650406259468940b381ca108c435809910520094029801f02e601e402d80b313f227c45b28fa913de20d44e440b381ca108c435809910520094029801f01fe01e4732805b066205f44988a7716ca3ea453389dd0b9e0104073811f115e114c059849b06620b54677916905ea07ec3da417d81fe01e402d8331084620a4012801f01ca0b5404c8e65105a080c0be8a791b4e297ca478c4c82fb0394211886b105a2d947d4817d13be274c34786e1045905f603c805b04063a8c07f417381fe0b2c03c80991cca20a40128209295a0e4209cc37b16bd04163668fdb13cd03fe2118001004a007c03c8099105a0394a5680ff142a284c505868f16ca072207fc001004a02644168f090b222cec0e58e1700721b343828cd1258d039604c84230002009402982cb105a01e4a728a54814f)) (q (ReplayFast.packedGroup 6 0x29ac0178655045e299a055c01d0152005403c80050156036402d87f901ca054c2c8825a81cb01e4002801506f656e4785802500a63d2a06cc0150dfe0d948568b4f1e16050c012802f003e29c42a28a768157007406c80e501563e4c07f80a900f22e5207fc01501ca52bc08340e5802a1c2ca568b4f0061036600e80ab02863de401d40ab8152005403c80050bea02ac96980d9001a359c12d40d9802a02ac96985f5015201e40028031027223cc12d40ab8bea00541b28b4522e200c6012801f24f1007600a803101562d942fd80d9021203941b8909516f6012436680ff003a04bc86b8b89025207e40818ac723b24a444158122825f042400a9095009217ec5e384eb085637cc256854327a62ccc79e8f2927b904a600a876f0fea2e240818ac7178a4762091c673010e150c17c8f3d25d1007600a8b65154e17ec07288f3004a2d2454d872f137203fc00e801506e22dec3668109212a01242fd8bc70d461a840e5845d25d232c411485230856139c0b68b88803b2a6c55380251c2e20ac00e40ff802a03945b285fb11e62d2484a903d021201e4002805b05ba0fb407f89f9067a2dc207fc079000a016c1f68b4100f2001402d83ed05ba00545b280e50bf623cc5a49095207a042435489fc81cb042400a8b650bf6039400a846d01fd042600a837b11dd03fe9c88da1004a01e4002825b0a4a1fd421a8a9a81cb00542fd8079000a209459a813b168a260410b40d98bf600545b280d9002a11b455e40d9802a20945a2813909e102ae0188a61002a02ac2ad837114d62dec06c8a670ede038e0598858818317c400a8371191d02ce3288655046e00ba055c03114c2005450480ab10ce21ac0598b7b018203663fa8a668183009403c80050ee241d2059c079000a00540188a6108220cb45748fa0815701e40028a09006229842f880151686408c5bb805b06f61fe44f79075004a00047ef8a6b0a8e000c7f0899c8063169400a80ab06ca02cc5b285fb12fe2d1406c802f0062030407540318b4a036401780150bf62d141b2897f00f200144778f9316864e840128b6511e2066c2e98061038632c4215803081b300542fd8b4506ca25fc03c800511de3e4c5a193a1103e0924005819b187e362c03081c3085632c2060c02518fa1dbc09a40b38b4a02cc0008825259502ce01285a5002a01e40028967016603047d4886b20ea500c4da8a08818302cc2d28967004a00540558365061e01e400280c115da500c22c93a1033620ac03081c3005e035e9108cb08183005405590ad14d6476c53340b394ce0054a5691db14d5007600e802e8157016c03c83a88077016c03c81e6802b00ec02d8079000a3d2c00a829a812f057c854401580f200540a1802f0076146a016c6210caa4e1a00ac01514aa00540168a590076016c03c90430009005604b803b005a005459a88710165005603c80050076016c1ef85f1002a32d4a618b70812f00ec02d802d002a01e400287f90156096c04b86ff0dd1025e03c8005002a00ec02d87f90156096c04b802d204621c45cd86e88157025c016870b10f5025e01d801500f2001402d87f90152096ca6d83d71ea617d465a8b70807700b400a8079000a00ec04b8585015202ac2fa94cd04b614943fa8a1314aa27e496e8e588157025c2c28143005e188401d80150182062c18080970b0a00ec060801502ba02a4016807901560012060c03b012e16140a1802f0c4200b406085f901d6352c32893870fea1dbc14c40c180760da4016815481572f2450b9355017a365a04bc09714ee025c01d802d00f24b740558a35025e0dac06b81970e2102ae00a80792479025e04b8369007601e400281970fea29340a18cc5005d025e01d8015012e12e40168079000a529402687f5078617c40ca8aeb08ba02ac3b7855f1b3627449dc89ec815700b400a8079000a29645e49089142d025e3fa802d002a025c0558025018203648ea8a09149629ac57a8a6481b3005405580c100f20094016931481af00ec51a819509b634fa060c02d007617c400a8079000a14dc097804911122a7412d40ab807600b400a8079000a2cd4055813b1412292c5358eaf13dd02ae01d8b35106600b400a8079000a096c4c689ad1771025e01d801500f2297c2fa94cd09a500ee01d8079000a050c0168f931ef2185a01dc03b01ae086403c8f93005a07ea01dc0ab007600b403c8187000900ee00a8079000a2954527803b04ee096c4d18097133102ae0558659005a01e40028f930c2d02ae016801500f228344ba8a4e805b01e40008025002a00b405583e50182035c06c85f102d2321a06cc079000a014c73340d78182005403c80251bda47542f8805318b601e40028be1024503069698f9306d2065a055c02d002a01e405580c10fea4b4c96e8a3524790306055802d0002009400a8079000a096c9d087e50182014c92480e48183005403c8c5a8157000400a8079000a1be438293a101ca3e4a016c001004a007c03c80ab0009005603c8005005a0ddc00a80011d86009407f801f015702a40a184d128f9005601683770156030400a84a7047d0056016812900f200140a1802f01b2007c32a8f4b00b6005406b40d9828600bc09493d500f200141118a4c815704a407f8143005e02ac31095bd14ed02ae07f8143005a02aca6e81828157042438886cd01fe) (ReplayFast.packedGroup 6 0x748c7803ba0562772005c01f002a00341b880790ca207145bd8655001600ba019c9a900b500b601d80b3006600742f48001003a12e4016821d00761c4400f8d2f27aa23e43c087830ece0264012800d009a03040178015045e188c49c807906e217c414680d50066402c26e867f1b0e068c24b840104d601ac24391530d7207fc181811501360a8426f404d80021fd4a53801d000212e4016821d00761c4404c802523b61694029849f0066175c370804c8133007c006801510ce01fe1e483cf103900ee01d91db003a00ec24f8015001a007c03f802506e22dec029881f0b8a00cc01686e1000201364cd86770a7500ee00a800d003e01fc012837116f6014c7c98001294d00ce0008015001a007c1b88bc90066476c85d881e806700045e4876f0fea038a016c015001a007c1b8801d097200b401990bb178e23cc40f80e50076034c89281c7009a092c8f982048077000400f800d002a272406b903c806700b400091db179100b601d800113fa00b43e6803301e100ee01687cd0fa2042c00a800d003e007406b8033013202ac01d8025017200bc311902b0002003400a801f01ae00741b88b7b0d9a045c49c80e7153d02e600a800d003e000406b88b68133003400a801f01ae00042bd88b7005d00ee00080ab157900b6016810b00020054006801f06e2007425c8033015600940728b7b00761c444fe80c1013240aa01dc015001a0dc400f802d021602ac0728b7b0d9a2ddc000802500661fd400e8079000a10f42f4803b061e22dc0178623205624e454f8b6b0d0e045c3eb82e305ca361c5c8849d01710396000801f001a00544f98abd01af1c044b640ab80020054006801f06e201e4002882510ce00c45bb805b07da5142019c015001a007c1b88033104e219c5bb8f78806719440008015001a007c1b88079004a014c2f88b7b001615c45a8862480630054006824700fd00b600e86591f21000600a800d003e01e4002886b0ab638f400083ed005a00c47e0402d803e007425c8079000a00041f68015001a1a542ad802c806300040188203001a005400f80790ab600141f68f93116900c6000801f003a12e400a800d0d2a21ac71e855b00f200144ee89f90a922a12016cb9f13ad00060168001004a00540068591003e20ac22c402d802a003459d86cd003e0004012855b00a6164400e802f1f2600b43e8857b124a2a1407f8a82805b005400f800d0ab60dc40178d670b8a00040128053003a12e434a886b1c7a164401689dd150a26e4584805b033601840e180d6805b005400f800d0ab60dc47c9802f16761b34000802500a6007425c869510d638f42c88079000a00b44928a8313e61dfc4758f4b029a016c3eb819b0e82325417182e500c210040fc851509322f62016c02f002a00346b385c51dfe007200fc015001a007425c802d0062000443580251a66050c00f80531b5250a2018c02d002a00341b8801d097200c4413807f11e60f2493d802f1b521b342e280e51ef200cc21d8687020d00ce00a8031104e00b493d8f7901ca00cc26a80aa81cb00b400a803124f603ac53888251be100c60188033805a003400a807901ca009400f8109024610f40a1810d0065048e01680eb01ca009400f801d0972551c6148a711bc600bc4158df08213009400f802d001a007469995b314e1039600a800d06e204fa016c015001a0dc4072801f004a00044338b0b005a56e40ad402d81ca007c0128827005a135483180aa805b003400a80e5003e009403f8827005e15d400e84b90d9a0f2400094e706e210ec343802c820f18849c340e5803a0054006892101ca00042c88b3b004a1e7453a86cd028629dcae487f501ff045c073cc9500f200140c6885c81cb003400a807901ca0094413807f048e00ca072c01d0972539cada40d98d8a215204cc623005d00f64158de3005d003600a8079000a00344138143004a036443594ad1f5200f47c980990df220642e2907512d2096a04cc015001a0364a568827007a3e4c03c82f2807b050c00a886b1f52007425c85f1007a2ddc811938b26f626ec04c40d9801a20ac0728d11001a050c00e84b9002a17c406c8945035e4dec1be8aea81b3003400a8827028601e406c40e5801a00544138025028601e43288053001603665bd887b06ca0c32006c0e7002a17140068b8b01fd003607280150b8a007425c94e706fa2d7c06c8a77015201e400292790fea003412d40e781b2039408380d901ca282c01280e714ed041e412837e81ff036407280790785039e03c8005003a12e400a871b0fea52b483a40e581ca00bc03c800501ce016c1f680ff004a11cc7c040e781ce03fe00080e5104a15ba073c01506ca03947c98079000a0094073886b230a04c49d040e7805e188c03c800501ce03fc8ed8bdf141903fe244801c81cf00bc311801d150a347c55340e5805e007425c80150be219540728365168a4e2c5bd80250c46039c553855f20561a044ee81a301f634fc80781490a9a013412084eb247219ca073c02f002a17c40728b45004a188c9c58655003a01e400287f501fe041c5c5817d2056039a083c02f004a188c03c812a81ff1fd400a85f1271600bc7fc80ea81cb01e402d802f0caa079a06cc02f0c42007432a8d21003e009400083ca8157007c00e8d210e19007600e80ab14be007c0128001104e))) (q (q (ReplayFast.packedGroup 6 0x3e4c0e64391838e0e4220bc7230cf51056305864c881b182c41844098c1619ca00bc60b002d0586305816081b7182c323402f81b600ba0acc159005d0ffe280802e87cb18e401743df8c7a00ba1ebc63b005d0f2e27e802e878719b401743bd8a0a00ba1dac66b005d0ece27d802e8753141c01741fd800e07f21d1c6d109ad06763fa819c872f1fdc33440f386c603ca0e6c1cd24e50e460cd92d4831b02240c641138746044a1c6c5f319f50e2630d810e870b4b4c6e94383aaaa04ba1bfd515022d02e605c8134829f1bf4aae40b78a1a053a011c023016d0cbe37d832e86fb1f645a9437b86ba252a1bbc7091b610dd647a811686e31ff421b42bd8e060af2013c0270d250daeaab81ee86d34d0409f4367a68604fa031c5fd00c50d963fc8cc686bf17bc2b0434786b2469a1a1c703293d0ce61b68da486631b346274329a5b604fa11ac23502910c9e32190a0864b1d2cac04323a1c6052218cd371027d0c5e8c9812a862b55cc09c430dab120572184d50f03dd0c064c581ee85f734c409542f5a79604f2179d3c9021d0b4e9e3812e85433e640f74289a37e054a13acf33021d04de7b4816881ef2b2c097407795a604aa02ec27502d1003602e834714aa01741a3800d07fa292a02dd0ed00ee0a2200ac61d005d003602e8347069a27443ef8f7f047635bc0288fd31efe08ec02e8347069a27446b787df065a04dc108800d01ba03dc62b80510fda016c9f7400d9efe08ec02e8347069a27446b780510fbe4fbc7bf823b00ba0d1c1a689d1065a35bc0288ca914a60054006413780ba0d1c1a689d1065a08ec7bf87df064e04dca2c8d6f00a21fb406e80f718ae016e2b38277149e413c02d85fd149904de6b7805127dd017602e813714190176503835313963dfc11d8d6f04763dfc50383531396282417990ed1efe08ec1088a0706a6272c40382a105a606842a6805c854308ec150880685e708ec7bf8a0706a60a244e542a19a7e0a82169d00f054302a41c042998702284a09bc5a519120144403829914121b7409b4299940e0d4c14c89ca812f02a46a1819b0bfa025a02dc0470e12016c2768085092635dc607429984763dfc14c88071ade322415040c183b60302150c8250f16285214cca0705320a842fb85fd05e62832150c2a105a50bce8fa8a0a854320b415042d384761fb462d86511a963222165c96314110ae6505926d14110a8650a8a0703360d4c4e588071efe08ec15082a9a33e2832150cd6f053f0e04504429ba4da12142fe8f2f0ec10a6650d813f068e2972146c5c30a8230b4258428981f60d9c193420b8292045c0b486db041509ae55a813f15f22aaa132c2870dc5097e5199129107500c646a80308497092ca8842559e1e220436888f51a61092e47e8881077a0d044ee424986460d641b0825a848f3d2c0a6400180023f32120c001070908fe000889c8477000456242398002223a0edc00103b508de0008f3a8467000494340cf8002033a027c001009d08be0008464845b00043b5422580023d02111c0012acd085e00090ca8417000457f420980024db2102c0012ac907ee000950c83eb00048c541e78002517a0f1c0010d49077e0008f1a839b000494241c980024d120e3c001269d0716000874e8367000491541b180024e520d7c00118f5067e000934a833700049994197800226da0cac001260d064600091b283170004592418780021c620c1c0011e7d05f60008f2282e70004618416d80020e0a0b4c00113fd057e000893c82bb000452d415b800221ca0aac0010c09054e0008aae829b0004518414980022aca0a2c00110d9050e000886e827f000455b413d800229b209dc0010c0d04e60008a8a826b000455d413180021822097c00114f904ae0008a18825300044f1412380021c5208bc0011551043e0008aa0821b000456041099482370451f4107843e0ffc5b7825a81d700040758ab681ff1954078c82b005d03ae0008a7d0c5a02a45c380e7905a07ba072c52d1722125a071cb910c9d035e36892be8187188c50d40c1910232a41a38a10814b15ec052860e817300048658d6f050d02ce567953a81571b44967409b8b3a16842f78dda803f007c92e409980a24aca03dcd85148101e636892b280b71c24a9b40538002471c518958314b50136054940480773ccc3688314806700048658de68063030c057402d99522aaa012c0012666255495e401fa4a2149c4b98d7924b641a4829401d8002419458b8a5a802b17dc5278baf06ce0c92006c0471ade5164006801d041e00546078149010a06c48c685692ab9005607b8014803b011c12a83292472077c00ac07b1cf65072006d459008e4f6403d8c0f0ace025419084ed08aa09540ef941c801717f478940058da21b7450883d114110006000800d005d000600a801f000201e4002800b004a209458a80310065002e016800b15360004087400b805a002c542801d00022a9c04c88470049003601680010016524c542400b80020054006801f06e2007425c8b7b001603044158944801700b40008aa7002a003400f85f111e60094005801d005e188c029804d24a200ea029c015001a007c2f888f306e22dec000801d097201a403283c51342463c3c4876327b61c42026c015001a0dc402685270509013600a800d003e17c44798025005a188c0008aa70016) (ReplayFast.packedGroup 6 0x1c095825b02ba42d421a813e800f054c08b8559022e07ec17480a5042e04bc0ad8169006e0574094815302be0f840f78829027e0f9c1f087d50f921cac31681670b1a02ec05088930ca60b9c4698007038202b423841678c5a16220adc0a5006e05743ea87c903f6043c38f816708561bf40ad812f042e42d4316812b03d633fc35d415b83f6043c0b3842b0e3e2fbc0fd810f02ce10ac37e8037043a0574052812902a61c7c09581e3068a2fb40f4815b00d6121c359415b8e561cb43918129035a057c0b1848311860a2a071c5ef090a08a4a998f2f079e210c0348414814b038c0fd810f014a04bc01b815d02b606ac4ac812b05ae0a4e0f781cf877220a4926813e82b7029409780370f9e1f240fd810f0e3e49b4215815b027e20a4598875d032d06ae07180a5025e07ec08781ab105207bc16b812b074a11820d5c10b01c60c3c052812f030e07ec08780370f9e1f2438f813f028610ac0d5812b05b20b6c16f41ab902a03f421c835d072a30d441f829d0c3e1abc0ef40e3814a04bc01b815d03f6043c38f814d019e0b54095881501a620a409f842b24da050c0d5925101c506ae24392250d5e07b42b540e396fa04e2052c0a50b8a161409a85db027a00043e780e3178a352c2de952b0525038e38f81fb021e045c0a980e303f2070c35a86cd193d038e0fd810f0e3e02942c281350bb604f408b803702a606ac37d842b01c506ae35a81e502560b540a680fb28ce0caa052c0a502cf00dc071c13f105211240f740a5814a00dc0ae862d1ab21f3c0a9812b022e000407180e583ce216a071d4671c5d02960528037027e20a4119815d0f9e2f840f7405780ae23b439e40a5846604e401b815d02a6057c0d588930f9e054c63e877d01c900de3e787d503f6043c0a9871f006e042c0e7812f014a07bc06782e505ba0b5c0958167027e10ac3168bef01c60bc4210813904660b846c1442185ae04ac3e784251c5d0bc61b1812f0bb604d409e8e2f199e1bec7788dea81c704fc16b812b025e038c2ed8135027a0a8c07d831f078630f2071c62d05ae04ac16e82e502161f3c8a78c1f01c638bc1ee844081c71f3c3ea81390466038c2d64167819e07bc16b812b06c604bc1e489c319d255ac05881e502ce108409c813504321f243108cd2814b02940a682d5025607ec087803706de0edc73a871f1116059c9e8847d0d6605a424e8152814b0ee40e7812f0c4200dc49b8135046604e4187810b0f9e1f54052904f05c32e4460f83970c9d073e01b87d503f6043c0a9815f039e0bc4170936102560b5416c82db029a24dc1198829027e1cb4311844e85e3073c0fd810f006e0ee4170c1ef019e0b5c1b1812b21fa034c4bc42df827207ec087815302be1c7c2158ed524da224c09e819508a614520e7c037039e0f5c1f283b903de033c88282d70255073e01b87d503f6043c0e781ef019e0b5c1b1812b186a25642e285fd027208cc09e8d05022d073e30f80370faa054c0af936102560b5416c82db029a24dc1198829027e1cb42274037806e033c1dc8037029a0b5409580cf105207ec08782f11cea05a40a9813f0c461cb416a812b05c20b7c3ea815f0e3e195424e912102c6073a24ec6cd09490bc60fd8037029a0b7c06781290faa1f24087815302be1c7c0978217105204fc215872d0c5a0ee41788589027a11747af4491990604e2203ceff02790b8e2b484068437171410b90a90305036e0008858806f054c25a813f0e5a1f540af821b0c3e00dc09582d705b20b6c0f784a3077100de10d84b5027e10ac0fd810f02a61c7c1ac8bef02d2036c01b8f7122420a1436683e5022e103482d91ac81b7187c09487cf0fa6054c0af80db042e12441dc828503de2e5c14782e505c604f436681170002361c361877b0939086e25a813f08561f240fd810f097e04ac10d8395078a47cc1e384c9222204ba264c48712fa38a225fc153027e1cb43ea815f05ae0b6416d81ef0772188c251c655089f073c09f87c90c51086e25a813f085607ec087815306b2462418281e5094605ec22784bf283e086c5bf840c84371d8c5cb847d22f642940ef81030b6e086a25fc35917aa1032227c71f17de0d640af83b903de0b94171844f0ec612dca0f807d012112de5cb847d22f60f2c85281df08b616dc8c044a383f6043c1ac830503ca462425a813f0856054c0af871f094610340f782e505c612dc227c1632ba6224c2278514896f0d6418291890ec62e5c0c184b7025e18b458744b783ca01f489083cb0f62429a251d18906b20fe45ea8b7f283e1d8c23e917b172e1acc0ef87b3094512d63e781fb021e054c38f882903de0b5c09583c902e612c442a8869096733840a444b199d207ac0f289c306b20f3c45c917b283e0242253c7cf1b3912967ed8116893717146a58134891714b4308885a83f71a640fd845f82e6117a244c655043111b609885ba87870f0c1da801088cb442c094445f82a61e2c08b4459869204a2228cd9b02b911260ae87cf02e62f820e7c1cf0c1911062ac8116887b054c21dd19f022d10de2fe8bb2886b20a40f74433a56610c69cb89fd0dea29aa215c1530e46052215cc12b0bba179c15c4337959a053419b8168884703ec57282cd1a950a8e66782a31c5d0aee6548a54856b0ad415d442180360dea0fec6d503f903ce1fc80f2839b)) (q (ReplayFast.packedGroup 6 0x8e41f68a050b0a3754005823b065a05fcab88171062a021c0db82bd142505fe02382c90ec209e40db83bb2b5905c604b823f190655c20a5cb17012d021e2fb8047010e03e40a5801102e205fcad640978016006411c823b065a04ac19980970ea21d840cd813f02521c7c13781b705921c7c74e4097812e04fc0cd814925a6006438f82ab1d3e0d2a155d07f10ba03fc0a9426f87f630e40f740978e8e08fc00c8097029103e607c8086812f317421a40878bee3c0a005c26f0e3e006411c823b012e0524095833302520c9c09e870300160b4c1a78747047e4f542488047010e12b42fb827909da0aac2aa8796869f1c7c8d0813e864f025c38f83270e8e066c09f83379076188c078432784de025c00c812b066608ec196823f27aa0c9c19b813f0e3e006474f809725a6216c1a5c3ed00ad0cde0a4855f02524b4c38f8b830eb606dc83f8797055606ba193c19b2ade0fb421a409784de1c7c00c83352ae2025c17a86ef0abe0c6c3a3908d0f250c6e0cd8d80812f375411d831b0472018c16985dd012e09bcab88019066a2be4509431b84de55c400c83351706393c50d823f082e284a15ac3cd04ad09be3a887610ea61cfc11f819b04721bf411d82c9010e00641378dd5066a09e414c82f484df0cb40958333025206dc22081af87ba0fb422191af03dd0066515801905ea05341fe8a0280eb197c32e88570f3209bc8b080750569035e2f38f00803328ac00c814d01ae55c46ea8239047606bc17987030016097a0d7c14d14061f7c34c831d160e34a45118327071d00660a680d72ae228ac36b832b035e117419b814d1baa08e418d8a2b01ae55c411d8019036e0af418e86d70bee011c3f68825064e08fc2b68ced1a9906be06b814d1baa0c6cab8823b003206dc51582bd035e0c7219bc0d7029a375411c831b2ae2006451586d70bee011c256833709ce150c2e0812522ea0caa19bc0d7029a375418d9571047600640db8a2b057a0c7422e81af904a06ba195cdcf05a50af66ea85f70472011c11d83430e060af403584ef0a46106c12fcd2905a500660a680d72ae2280c3ef8a2b071e035c195831d04be05346ea8239008e08ec19685f71e06052c00c817104522d8c9de83dd066d05c67218170866f053406b95710fda209483f823e80330cb40a68dd50472011c2fb814b04763c0c06b832b063a0bcc515825f066e0064412859929820e8a00cc019091d0cde24084751c862352195c25f029a375411c804704760cb438182bd2b5a0c6c2fb8f03012a495a18dc14d01ae55c45158a030fbe0e3a12fc14d1baa08ec11c806305a6177406b957114061f7c57c8a2a81af05346ea823901ae0a6c50187df065a08ec18d87510e3e097a18dc29b06860a94384841d008e0b2412c81c317621eec4348569146646540358615036e110c1dd8bdf1439035e11d8239029a37541968709083a011c164825903860cac17990f301ad0a9620e870905920a9413c40d78636035c515432b808e05342e280510bba288c08d814681af035c0a6431b883a011c164870904b2070c30a8c2286170cb41aa89dd0bfa30d2174c6db0dae05a2173c2e906960172154c2e1055208cc68842a9855212143818ad505c20b940be8b8f06150aa617082e50e06121456a831b05ce284c1548a1485cf05f43ef82e686370b840a98117233e04e2185c077101d0b9e1ba834d15f22782172c70300150b86381924885bf2cb40f742dd86ba4f4214ec44102a50a2e1998128848309041ea403f822e1a3c01f421b972e506493141fb9df2401a0e0ce19027106b693686fd05922e4c3594177a4a211fc2f99251231e149c20a831b02ee0794018416d860e0c2c0f5816c835734fc909900e82cf0d74778837a82c7195460587ba82b736741dc41138dfa38e2050c13f0c5a089201fcf51025d001e00380a103dd00de2ac8152800f054c003811702e61e2a003c007025e02a40a9813f0e56045c0af8c110c5a20fc0898558800f001c0fd810f02a61c7c01b845f027e10ac396872b014207bc08b81c7007e1b3437e843b02d206c409c8fdb029a25641ac840d1ee202ee3b1848707ca54cc2d084b7138900fe0e381170d66121c05d8169036244847b8832d007e0d640a640bb822e057c0a781630832156460885b8814b2bdc0a640a182a60ee4add8116808311fc359402983061b84020868f0aae1b0c64f8863093207e436583dd005100de01b813f02a620a40f7811728ca057201bc0370c4605740a981170ab20f8402bc3b903dd00de215815d03f6043c003871f006e04a402b8d590255015e936813d02ba054c40a8169022e0004370868f15e204e44ac814d03ce0cdc718403782a610ac0fd810f0e3e00dc08b855902ba06b433f815d07c2059c0f74037821649b40c1400783f6043c0a9871f006e029409480070176015c050818304360f3c09f926d085502860ae87c902be056c1f083e903de20a4050813f0e5a06b431b867e82b705743e787c902be056c0f78829014204fc396883f075e122c200415b8f9e1f245c3813f02e6217202bc0a5025200dc0ae815b02d207ec0af8517035607bc1f0834f035a47dc89c90cd083e0e6402b41ab905204fc31183b882cf19541dc40bb82561f3c0ad87c904b607bc41484be815b35640ae40a18e5620a409f4007806e056c3e787c9025e) (q (ReplayFast.packedGroup 6 0xaee15d8a5285e702a4169c9f10fde29da15ec6df13e10ae636889da856b542453b42ab9c5e0d74211406d80da2a0a14cce23052f37dc508428d95c604ce34b89f8806b00d452c8a1f14aa455c4f6403582662b8c515803513f104ce0998a2e84832d1c6d982408517071c66242838306220213bc10d1e1d032e03280ca84e30024440425f971e203c4978a1684af195463c425187c20a72090c12100fa165c2db8b9c80c304ec0308120849f19641f0887e80c3083c030423b843220a44128655038e4912116c11703f21b4c64f41059ea621fc119827706761e82002c717000e045c321800502921da40a48437232e04f2002c005022e00140828363113204e441281ada33e054a082c825000a019e0a9882903de08640a6822d022d00164148825020a290c0028363113228ec8cf8a40800b190c4348067163a21541e48829140a10dc1508395000a2e3a082c7ed0c8621a40338b1d10aa0f241ca843704760014082825b035a08feaa58f0e820b190c4348067163a21541e488250fbe076c5018a15090e06b43598105142508ee10c86550c8621a40338b1d10aa0f2421b882506c622640ca823b0f8e1f7c49a8a0c84771fb4434825b059235947e98890802f0edc1c98017077108be12782510e12012a113d1b900f9049e0788000810f351c0f74019905a054a004c009010e0062017c6fd005d021e412813f025620b40934019801200640008227010d08b632a8370844321a4214931d081e2154110842c844f002400092d302b5068e38e882d03de11cc1d488d507a60a3207cc1b501f105fe63e8138812f22cc49d408795ee07ba041ced5083101de1f9885a805f010471c80c7052d002600c833514260024ab8825f00320cd4004802f1b4201dc04b402f80320cd4004957100ee284c017823f082e286c04b825e805f20940cd8019066a0024ab88a1304be006419a8a13001255c411c8af90b8a0a041c082f48013006419a8a13000a0e54004817f047208ec19682c9005e1b3436e86d105ea0bcc02382a5068609e4ad687bb036e15a4035402f80320cd4004802f05e60ae4043822c805f0cac3ed8082800b006419a81a3005e001411381db01064242113c02f0472006419a82270dfa4242113c02f00320cd484881a3001208e4002802f0ece08ec16487b910d2089a116c19b17ad00160d1823900320cd4004817f0d9a08bc0208e39018e0014509402f845a068c00c83350d9a08e43f6800902fe2bdc42c8a051912195411780411c72235401780c7015d08be4018019066a0bcc6548a12845b068c11c8019066a025c0cd8bd7045a01442f382f505c23682116c1a3012e089e0cd808397ae08e411d82c902fe01442f382f50e121074031811b0ee609e40e18083044723540638c46812f08e4004817f0476025c43481ad03b651a417a81af854a01ba04bc019066a55c4412823f1052025a0d1c2d30152006419a80872222286a043c82912560862005c85919ca19f2004c009047208ec0bf808700160bcc19682c904b2311417a4009847608e40bf808725a60cb4164801900121d0c3a281b7035e03fc42e4009847608e40bf808700120cb400582c904b204f417981db0e3e08fc0a5c14b1e99049e0f7847301e10026196823b047205fc0058087003204ac1648259044604f4179846b04de04fc0af810b08224b4c00481270e8a08fc0a58729045a12ec8098ecd0d0618cc136414b8da6045a093c067036e06bc42e400980160cb411c817f010e08ec1648259040a002412b87a50f561e7c22e813d05e6194432a81170da6049c24980f10459049e2f985c11e5e08548ba806b024e5462004c23302724b4c196823b047205fc0058087003204ac16a82c904b2088c09e82f308c611ac137813f02be076c38f814b034606dc81386830e8a130c11f822f0e521f5c21f857f00121a8a0a5c23b02fe021c19692d30466052c5bc8226829708ec11c817f0016021c137813f03b6052a12bc23b047205fc005808704de04fc0ed871f1d360cb411d823902fe021c164844504ae0f743a28441047d09be1648b1d10d20ad2111c17f010e1174005832d047208ec1648259040a0654111813f0b8a076c38f826f0e8a03441384259808e1c248eb828304b109be09e84c5097a08b611f876d022d088e0dd8fec82ff00646ea828b0255021e005871f010e05240bf813d044608b497a417fa5a6021c0a4812b00160bcc0ed8019038a05fc116823f27aa08bc68c8eb90e3e09bc09785fd07ae2c42137c4b902be15cc2bc8577075a045a116c00b010e20940e2417f845a021e0058019066a3684ab88087047e006419a87ed00160bcc83f83111cde284a04bcc5d1409021e043823900320cd4005831704761d34031832a810f55c400581db010d002e00c8097066a002c0bf873f212105fe0058019012e0cd46f2414b8e3e3a6a005c0971baa08e400582d3029605fc17a829b055105fe00c8097066a05fc3a8819b053105fe04b871f2ae21bbc63b414b80160b4c04b8dd5047208ec39f8e4f0e8e55c4031819b010f360417a400b8032025c19a8dd504760cb4005873f0e92393c3a381b7162e0f741f68a05235e0514223400b829608e404382f50e06002a043c09700320cd4196823b1baa0f741f68a05010e05c63b081b70776089a043cc972ae1002e00c8097066a) (ReplayFast.packedGroup 6 0x1454187ed03924a7c7008859014f1af4901402d8136003400480a705ce00b4067c21706ee04d2016c02d0136003400480a705ce0d34067825301b354f44ee40cf8136029c00682e7069a1fb4654862d05921c244ee929d00ce002a066c62d05da16ca016c0050059029e2ee8298813700140e4809b056a29d204dc5dd00530014014408f85ae0b540f789370299008e05e80bf0e761ce420c8023114e081c6778313031203ba03fc3f903dd019e164837904b1009e1588579004e162a027c1390ae6071c08b868721320e5c69e81f50ae6057c16a82d905b6178402785af08ce213c327403f8da2253a014c1c9110100160e3882500ce00fc014823b000a01fc434834a800b08640028029029a20a449381ee800b00fc0338029000a0eb441480a7065a026c32a808f0caa3d2c5fd8a3e813727a45fd8a28807f209410c809b005220a4067803e813720a410c8029000a026c11d802900ce01bc05480cd067e2202066c0a917ae1b7c515409b93d2249c4f5406f842e00ac1434067904a026c0338029800a08ec1ea8869005208641e489c306b202c405380a900de04bc3108575019a1d4442a84b105e21632066c23b104a001c002816919d2072c08781170daa2c9a037c3d5005208ec1ac80a719d20f24434806f00a203343a881ed10aa0a142da828e819b0f540148219296608ec1ac8ce9079221a4002848d088a0b1c8f340cb80a240740fb40a784760f244348ca71ee225c2037c23b07aa00a4434835919d2086400283a502f60be4a59848c80530f540378219013600a409c80a7022e19d40ca8406814f026c10c80a9005204ac41481ef05ae20940e08152805308ec1ea806f013604ac002816902be20940a982190caa029c08b80010cea04f406580290251029e04d8219025620a40f782d7104a00fe01f81528137209410c895107aa01bc4148005014e19d404d40cb8be60cca04dc7df019a27ac52082a10135029e41480050fbe03344f583091482026e36f8bd680df20a40ed80051b4601bc00282e7019a28fc5fd89ea810f171410b849b15ca03ec1b182cd200101be095810f104a001c00281691a6e045a002c0051f26036411d8087014e1d4437e9101104a0b2404d80cb00dd036611d8087014e1d4437e910110d20b2477c836109d611146248b06819708ec434826f035d029e05380cb010e001402880d903b609c206cc23b10d20f241b68b6907ea10bc4148193163a088411d82c910d21c245f181af160e0362053c087014e08ec1b080cb059221a410c80df153629dc4cf8a670e122f8c583829681bf032c0028051014e02a410c8fd3104a021c11d836101960b24434800501be0f2464e92ab163a359444840a78476021c412821906c2032c00280a701be284c94e8859023a0dd206fc1db00a2037c6518a8281bf076c7758ca31f8d032e065810f022e08ec1b080050272021c4128153059221a43bc9119027a08cc3848be3160e364461140cb829a045c00281390432198441481ef104a0dc40a940a784760b2443483c9194e02043ab80d8810f0eb40028233104a12cc0a94005838e08ec1eb88690592021c00287510dfa2094880809b040a01ba04dc23b10d21d440fd4087847621a41e4836d07ea2da4414842f03262c741838503014e03d41558220800b0f5c06f800504760b24434826f0be60de41028087084608ec2f98087048608644148869263a102411085bb089a2ef44268fec810f08ec434844508962c1c4268fed02ca148409287bd2106309a002c00504760f5c06f88690592021c06581db03060e8a043c00504760f5c06f821910d2209416480870bde01bc0dd8b1d0b3a52cc49940878012076c0c1954b1985001611d83d701be20a443488250592054c043826f0be60de40028205160e113461181b508460882043c23b07ae21a406f882500020b24043809b0197032c38484eb1df637ca04dc23b07ae037c4348825022e0004043836102e6043c164813d0da6225c081814b01b2113461186c50eb22c740bc832101365214117414b84760f340dc87a681bf08ec1eb886901be09bc10281d9104a037c11d83d710d209bc0a5820584a606ba0ecd54b0099037e06f821880df08ec164870910d22f8c583806f1122215484982a72a7d037e1eb81d904760b24384886917c62c1c25c821703b6037c1028a75194629da102c3d7047608141b08297a966308a102c57503b608740048315052e081488589da840b1b44515802113b9052e0ed810f027a0814003814b02a50766412821703b607641d1d54b17ad076670b810f027a04bc0038d7d022d047e1d18a14810f20a40a68173010d037e0958465025d008605e88ff0c5618bc2c7920703b217b401080df023d0f8e5148927147d0f5e0e383d5875a20940a98219075a3ae40a443d3aa8a2f5a1e7c43103ed015660f867d0cfe0f8c02a850e82d705ac28743af842e55140fb43ad8432195441287ed2829097e0c1825e8753085c44043a585460be4667425381f62c1407c821f04a50e8e1a689de873327541a68a0a869f060c5eb40cb84760d842f788831eae032c44f434b9052122499e43438abe01d219ac5eb13c10cce1b1842320010cae9d8805c864f282c2b98a0c862f15d476e43158012076c661407f80fe08ea0e0c1170d1e0702188c2f50676354217ac5dd1445))))) (q (q (q (ReplayFast.packedGroup 6 0x17140c18ae5035611540ab40938dfa12142f7841b122e1d8410990b100d6024c122946a836f066c163829e805f066c070802f024a0aac0cd82c701a30e0408e402f83360384166819b05560b44243828306f217cc0a780d1036e0594017861f0e3e0ab2168c2ab03360b3437e828302af17cc0ab42cd83360aac07082c78dfa492215acf0f1102179c53382a51441004e009840085630e0451b41579e5e538a057c3f906c21bf40b88e390082507406380af0d66055c243814e84f70fe41b086fd126e220c2018f57105a010413d876107763d8c741839285570114031812b05623e4c119815d027e2f8415542b1808a018c09582b102ba04fc921808f15e50ac603180450b4a0574095813f00420274155c2ab03dd0276296813f05ae366c1f08be10a7a41f467a8187013a161a155c82d000e2bca104c52d182221840c6c4f7010743640448082808b018c0228139021e045c0d680e71f2608cc09f815f01873044056c18d10b9011603181c100c6008408780ad0386011408b40778c2201dc24b404582561b4c36a813d02d217bc022800702a6082409e813f02be43640448ed5083230443c585590cbe030c27b83f302990116095813f008a0cda153c0a31b6e159c1af42a595ee1b041b2429990ba36241ee8db70299011636980f1027e057c3c78ed50089028ea6f8d6529e5011605186550c461ce439d87f518222e4402284f7030a1a0214bce9f07710826104813e815b018c0e1810f015a045a002c0050635028600280a082ef00140bb4291800a1032147c005082909ae002826a81d700140754285800a0ca2012c005004909e6002932084ef00144704271800a414a137c00520810976002903c84b30014a2b4255800a115a121c00507190896002822484770014a014231800a0c62111c00505a10886002837e84330014648420d800a0c72103c00507210816002927883f7001497741f5800a202a0edc00506d1075e00290d283ab00148b941d1800a4a920e4c00526cd07160028366838700140e441c1800a07120ddc0051c4106e60029430836700140d941b1800a06c20d7c00504b9069600292be834700149f8419b800a066a0cec00521f5064e0028ab0828b00140a24143800a050a0c4c005146504fe002813e82f3001452e4173800a286a0a5c00513c9051e0028a7e826b001455a4125800a2aaa08ec00514dd046e0028a8c81f300141ec40ef800a1d9206fc0051545035e0028a008183001452440ad800a04ac09f815f015a054c00087f50e52022476a84190f16197432f84f710b60a4464f40ad905a00143fa8687025604fc0af81ef0742067469e914f09ee20f476a80a38e760faa031c0050392018c54d80a315c62a7a051c00500c62a8c051933714a62a6c0568051018102b654d8043203a54740028a531546072444082751ade28a4a20945c814700140e480e1000a018c54d80210392010c366901d2a3a011c13a8880808f17bc164804706f210740d3811b0159018e00281c904ee00140e4806301362aac5098a5501c20eac021901d2a9609546b78a2b282e43c45d2409b800a026a031c005014600840e480e104aa253ca9d83790d9a552c1648ddf023603e403187730386088a061c36107f23a1c2558882815b09e4106814681470014555809b8da2142a04bc00517f62802047c0f10071019e00281c901c1013e00280c2808700142854021800a010c087813f00420524397812f0392336a021c0050042010c5058a7514fe29ec6c78a4d2512035c4f8838315c2297c10b813504a60022021c021005b04346e74027821a253a010c027000a10440108009061e00b409f812f0c5a04ac0878117038e010c09e85db009e019c0948937033d019e002813f0c5a3472021c005038e00b408b841100420024187812f02560724051804f00ce094c0214067813604aa027c005027e08cc09c8573213241cc42e8b91072e0fda010c005005a04fc097862d025600840564027800a00b40ae813f025642d40974023800a444409f4021800a00b40978021027a176c09f862d0256043c0af81c9022e071c369895f009e1694033814d05aa36642bc85770046009a033c005027e257c39d86870da611bc2ed862d02be169c6cc80df080204a42e6893703a20b7a010c005005a04ac0978021042e04d40478411027e18b4087878f0392045c0e380a3029a08c40b4870905920a940338047083a0de413c87bb012e08340d18cde814704d410b80cf008724dc00181ee8043001408b84b9082204fc316812b021e057c3c781c7008605a438482c9014605340108129054a019c023841d06f209e43b987bb23ae083430a90f30aaa3b5c9de4021800a043c0e480bd0042009e002813f0c5a355c1d885a7004e043a051c00503921e3c0af813f021e04ac20884b9022e071c02181690c5a028c06f812904a604e42b991a10d36162206fc005027e18b48858d570742015a051c00503921e3c0af813f021e104425c8117038e010c0b4804f06ee026e094910b01e2026a021c6870c5a1d040eb86d508de169c21f8419110e230447281d5183e3dd429984f7034a010a04dc005014604fa016c02d013629d46228a5e813700b4aa582871c4500b604d800d001200b45058a7505ce033c134402d800a026c004800d005a2a8c50880cd05ce0d344ed8a9b06ee) (ReplayFast.packedGroup 6 0x1c001800b022e04ac0e380130012066c010825b026e07ba010c4b908221a64085813f061e1e3c10e82e5083a0d5c09781f9119218b445d86f7193e054c4168bdf03dd001e0858003001608cc09c81170256057c09f81c7021e001c09e843d0042013c0ae8be101cd013e0098009061e066c2088357043a096c0f791e50771008604188c6800f043c11981390256057c09f800704120572003c10f004204ac09f80130012066c003825b006307bc34383b90c4615ec41f82eb0fad002e0cd800b14260a7c00981c70006002c509803108ee284419586fd141a013c242849500a9013e5068c8900a2066c1938bd718fa1afc2d54031941a066c16584771422014414d84b9141a32240b98013065a1e3c0cd8327141642643168bd70dbe279c7d384c70b5a0e7405b80b101ba017c340400b80060144009800d038e066c1a680310016275c4ee804f12c6274a027c013009e01568cf811e809f1964009834d02960b9c37e82c90e7e49b40d683988017066c009800900060034018800b0126004c1738009001a00c40cd800300160d3402786fd059201440e3832d00b60fe40b880550771016e001805b14ee29040d78bde80b75234a19919f264e2f7a005c73f05ce1bf41a6804f00a2071c02d81d1028e0b2407886210015016e0e3873f05ce1bf4164805100af03c402ac6550c46002a027c411061e02bc14d8041038e01445eb8273229e013c5428a67253a2a9463e8b910efa128445480ed0982232c0b58682809f1b741154041853602bc37e82c90e7e125402086b50226121ca0e80c703d2053c10f82611aaa1e1c15782228063004c173834d00060144006800903360084018800701b100c602883a28033046c09289630239001e38481a68007071c0098009009e04ac00c800302520d241a2816902ba001c018827b047a021c05e82a48063013c0e380190006084c003c013025604a41a48169068a057409f819b07720c040039073025d001e09f83a101fe001a001c019009e04ac09f80130012066c001803102ba486c1494031827e24dc23981ee8007071c196805b00060574075800110b60f747ff4003838e24dc02a81ef0062000a00cc04f022e04ac0098009038e0cb40cd8021021e04040948349068a05a40ae80570caa01fc08c813d042646b4116801882331c240c285ef06be2ccc2dd856705a901fe6db829900fd015e095801302520d140ae834902d2057c09f8009020e04f402b86d3182234f40c64107830a17bc2dd8d6507850406196900f1a7e153402d840903423ffa02dd00f1a7e15340e383c300aa062c02d816880ab03ec49b810703dd013e009819b054e0564195810100aa05cc50989cb05f6013c32a838114120b1c1cc82fd023219fa02ac101002600340ac82a70822071c3c7819b069a052c4ee86550c4605d410b83810cfe2e4402a410180260cb400482a702b20cac00682c905ae1bf40e382b1142606dc080804b026248241e185bb0b7a040c9c1410180260024006832b07720cb416482d70dfa0614169810301e2040423c82cd07fe13ac008817b042254d435982670f3e0afa16bc20f17cd0b4e16983c30b8506de00981b706550ac600982a702b20ee41a689dd02ea0e64009834d029641cc18042238e7e1e1c3dd4185895612b42758db682eb004c1a6832b03360b1c1c089d282b3004c0068009038e066c49b81591426368c1bb829e82b3004c0e38009001a24dc07d82d3054e0cb417383770062066c0ac80d1024905660cd862302b2088c52041598c462f7c1584055830a0152018c17505921bf407d83c30b863ffc275854f095e15043dd876102b200c216ac10308110a9e01082d5054e28445098d7313950a9e01082d5002600340e3834d13b6277415381832a790a9e009832b00121c2416b83f9054d0b5e1a6890502960c042658c11031b453c0c642d580260034004832d11310b4e00680090336087c08382e7140907ce0f980d6857b0af415b8a76857b0adc15e894e85a3021c44042cd89563b82007c405001d0a9617e813e850714e40c4427394821b7451b4007800e20f212bc6df0dba27ba009c1c70025084e09f8623033d008e011812e839f04fc09780f1039d036e0cd80e08027066c00980db04b6084c097813f01ce073a122cb9107ee061433f42138026036c0ccc19b1af6066c16940db8026036c097813f033220b40e7c007234106b6316800a833304fc316819e81b7004c06d8193833622042ee8d510172282c0a38a7714460f9c0cc8b170d82253a0abc19b1101036e06d8013047a066c6bd40db8026066c06d81571af6051a0abc2b714ee3c3c44082a5050e033c51140db94720adc060402f8caa036a009c02f03360aac095801304b602760f7882d0002056c0f740138026057401e81ef039e057201ec3e1173e0272009c117007a004c09bc13900ef20b40d64013807a045c0af813f04f60534416815318223b3403b8ed504e6004a01ec2c90dfa045c09f81370272467c63e81530ece1cfc3dd8b310aaa065401e413783de04fc07f8007187103fe37e873f008203fc14c402f83360384017819b0556262478788810bce04dc36f8a66805f066c01780e0812704940e8878b032500be0cd82ab005e050c0498157056a084c41682570771084e0cd82a11101055e155802f0286024c37e819b1102)) (q (ReplayFast.packedGroup 6 0xc1ac8f710ec21d8c24383e524da077a022c94f008a1b3400395452492019c02340458006253c3668007082601d4924807700061f6402240778006253c3668007082601d492487d902ce0ea2023c003129e1b343ec800700ee5514924807f0056220402386d7064501c603889fc80ff001c92482d080ef000c4a786cd0fb2001c209807500be4924022407584ae299c37a89f880cf05145b983dd00ca19540c7406580060d64031876300d212348008b6f020646dc28181eb1c21018e001835900ca0f1c95594972ae9017e001835908261bec0b38ef10092271423c84ab059a2e5c35984e907fe47cc02ec7af02dd015600183591ee21d8c02a805b024634b4148405b8006106c29580e280ab015414840578006104c1ac8f710ec61d8403484872a66271414884ff03c2074c275848c80ab265c001404f8006104c01483591ee21d8405d403f8006290436f86d713d6104c522402980060dbc2f98c348027000c15085eb212a273a003c0670052004c01f8f53000e294c51f839b14a643c4a2e4007800e070c04d8d7b14ed00fe0148007007e29d400181c311023c3c2f2954b0056276a01fc029000e070c01f8881008f000c53b83db0bca00ac4ee404580de2202014c1c3005254ea01ec4eb049100a600381c3005202e4440403b8386381201ad373163100a60038043021a552c0678028804f0ef42a940078386004c003953a8027070c0094007800e04240e180238736109c5c34007800e009c01180430d9a0434aa5804707c6000c0e186d113ba17ac125402783862954a848a528047000c021954b010200861f290a0800f070c0038013824a542406f400d83f2002e1ee8248800f070c003953a8013000c1d28438800f070c11f8007000602d4021803b1bcd001e00185ef010206140838481166616ec08184090a86022c013400594aa294c6b989d08007071c0018005000e052408b876f01ca001c09f800503c6071c0cd8023061e000c0a481170ede00140ae812b00120d140c38858801300140ae812b007a0272003c005001a00240c980068013001c004800a800f000c002800d000e066c01a4009800a003403182e1000a000c006819b0025001e002800d033603840038005001a066c1d48005001a018c00380030012097c002841b071606041204009800e0014006806300060b8412f4007800a00340cd80e100120014006819900c600848078d3f0a9a06ac5de801b000d0086031819b15724922004c0090017001400680da801300140068003033635bc00940078006048c8044005800a045c00181490382071c3b7817f000a000c0a4876f1b3a001409f8045025e18b40cf800b0012001449b8007004205a2022c003000a05243b7817f000600140a4876f025610440cd804503de065c48d82e1027a216442d86d90685002e0cd8005038e002c0cb8117008b000c00281490ede056a020c82d0855002e00280030292045c3b7817f000a0aac095813f008204bc316800b02522f7c0f78045029a442c0104045800a04fc095862d0006355c1d885a70292045c0e3815f18d21064022400b800a04fc020812f0c5a000c0a4812b02be10440cd810b0b4e002c09e855f1a42176c41d865f0e6a1cdc13686848017001409f815f0256000c0a48117038e01040978253029a002c022cecd01d2304427b4041800a000c0a4811705560b8409e86d90abe08743b781c70822216403a885a8017250c63485a708310016001819b000a010409282850015010600280030336010450982fb27010106020800506ea0cac022404180060014020834d13c223c44ee95250b8a085c140818280830104002837503362b8a020c00500063b444f0402187f2028c6db83b507fe12bc1668fd508d9001600280210472066c020813304720116001819b1701010611c800303362d62010c0050fda000c0cd81b100420b9c5098a17140a24dc1c740218042066c0204021800600140cd852515c6081a002c0050012000c0cd8021000a0114004819b1102018c00185c50bba08f41409545129d0116004815700060024031819b0b8a17742f3804505020ad451b404585ea0c2484e8af680172be409a40058006066c002800b1426285c1c78003142e094c50485e72a49002e002804f126e0144022800b00060c3c0cd83d300a20e1c00187ed08220b9411e862d019a07dc02a8aa7253a4e6c5cc824480ab0144001819b15f22a240538c7c800b000c0cd8005023a094c028826a800b000c0028134809f0114001804f00ae0b9402a405780a2000c0cd83d280ab01440fb80f720e60daa027c253000655140cd8bd70b8a0cca022c003021a069402885e704a608ea005c00b0089010649b80e08043049457181348017000c0cd800b00275514787400b8e06069c12981bc800f4ec422c812a8007000c0e38013001604ac09c8233000e04a40be8349068a05a40ae80210dfa0b2408b81c7027204fc8cf81530e7e015a010c12b0026045c0cd80208063127c2d88bd910ba03740fc83dd074d0086087815f027e030c01840078006002c1198139022e071c003815d17c201dc0f74007800e000c00582330272045c09581c7002600240cd8021027a0654020805d04b61b84073815300022bea020c117087a1044085813f008204bc3168cf3105a2e7c84c80bf03de0fc41f781be8043) (q (ReplayFast.packedGroup 6 0xd6003800b003e006c8d58025013200d41a886df14a900d64f691f513e10096003839f00fe022400dc003000e0e7c1bd82a31c5e006c2058e551245007e005801f034600945cf811a804b007c003800b02f20d4c0a58125004a35bc068401f804a002c003832d003e014401a8003003e0144012800b000e25545eb954b016a001600283530572277200fc0250016001c196801f008a02e40038bd72a9635bc0028353007d007e001801f004a002c0038955002600141a9921b139d007e012800b000e0cb400f80b9006b2f5c022803480771b4435f81cc806b00d4368803a803f000c012800b000e255400f8051007200141a989cf049e275a01cc00300e60e8a00fc0070fda03c4009800505120d4c4ee93ed139d004e00f80028017000c0098125000e002c0a5835501ae104c06f86d106820624012828517ad002e001801301820494003800b023a00e40c4833f01ae104c0e183808073004c09280c10016047436e81c5007204742f3800903a200643e381ba8073047409280250701002e001802b00ce000c07a901d038a000c07a81c300561fb40048ca7087207441e291e7001621fa013c9f706aa276a009c013004e00e4001800700a23db4015807525c500e600180270026014420980af0056552c9714027802601443ec80270112017404340278006004c01c8413004e014400386550c46011c05e803f05de04445b0404780060204003832d1ee2004c01c841300a21f643118bd70d9a552c2b48cdf05921fb43a28162807300e400980510fb202fc0238049010d02fe01c80130113014404440bd950a2a0c6b989d68073000c0098413004e001c196806100a203c401c87d919be468413492d680c3000c04083e500c2017e001808107ca0b2438484810b42166c02f830305fe08bc26c820f00fa0f2c22d405f800602041f284810b42089c1e58d6508b612a41a384eb166e0042013c00300a21f6407a83a28027000c3ec80070026009c02f8f6d0056021a02fc003004e004c209805f015f000c3ec824a80bf000c209802700261f6401583a2804f000c00987d9000e0cb4013805f0112015c0578c51138a0a4439f80870df63a32057c7d900ce021a044c7d9203a2f5a02fc02700261f64044827700be021a044c003004e004c3ec831f015e021e03a8bd6804f000c00987d9000e104c01383a280d7000c2f9806a804f000c6b280bb08260b2438480270c461f6466f8087011102ee00194f3068d02262b387850f75021e3ec8150807f27744ed8dff13a9009e0018253030a1c242098d650fb20cb408383c30b86040c0088567004e00e401f854b19be20f430f8395002a521c183403f8006009c16487bb0aa6067428f83ff06724044a0f40278f0a009a009c003000e004c01f8f6d0056093201fc00300de1714003803f030601ae8c792510a4e020201fc0030fb20cb438480810ad212041af82290b3e187c63382268027004c03d803f00d61bec0119249042d01ae00180070bd60cb403d806b0972200c2d287d90fda021c13a82171ee2277448289c90d0e188c3a08cdf1e720df40448401087e0e5446b92e7039622340fe86a70b0611743eb8229094e0a3c3b381fe810f000c03d87ed1c5e03ec18f8c3d07ba2ea2035c003010e42540108f7123e64ba4035827d02de0ed46f9407b8006060c14380fb063e403c2a68c26807f000c2e28709030a033c040856909021392009c0130fb201ec01f8bd680f701ec009c013061102de0a195cf0ad502be1da8e1a814f506400140a380720ab204ecf0f11021b3492480508137000c06983d0812b48d408e405d80ba0122045d20d000501fe001835d087203f406981e504e246042d0847f2839011692f80028047000c033802a800f0114011812503ea008c02281a3024a001c03f809b023a025410c8003000e0114011812500fe068c04d811d011602560018955012a035a04dc0a90df6121424a81c92add025636f8dcc80ff000c011804502f2001c03f81b301172f040e4838480ff000c092895503e5008e001807f0fb2011400380231ea600740458a2b154e088460385c5051a551414082cf14ee17944ee408b800601fc02280231ea600743ec800715c6253caa28f190dbe03dc4fe82cf2af5008e022802300fe001c4a7808380061b3436f86d7241a27f203fc04500fe1f64011808b1ea6253c36f8083012a27c44f6911513d502560018007059e00ca045c045004601fc3ec8007129e1b7436f808b012a024c9d48082812b27c488a89ec81270b0c001408b80061f640dc89eb10be20fa03fc045000e008c03f8f53129e1b34041924905ed020e001804500461b7419891a9162d008e3ec8a410046295203fc003000e255417b8007129e1b349248256808b011403f808304de367a041c003008a0494003841301ae1b7c04181470bba07da041c003008a001c20980d7018204941418003008a01fc09280070826035c36f80570462203a03fc045024a01fc09a86d715a2011403f8135024a001c5da823100520a1203fc007008a030403f8003024a104c06b86df038901fe00181250826035c141804f809e011a03bc00322421ae40f58122808b011417b405d80060d647b8953880931bec033815500920b8c001806700921bec1ac91f30ec6192423c84ef012a0174359406780060d6437d821a808f) (ReplayFast.packedGroup 6 0x2c0128009005a00e402c801b007500e6016800900a2009401d805b00370024028802501c2006a016c00900a21f64005802d1202002402880d3007100b60048051005a00ec012809b086500ee0048051004a0434959402d817a0024028804b00710026004800b00762b3c01687d90102220201dc025000e1fb401d8fff07ba20b49eb4081801600946a882f507ce2c5c2ee909c801300b4004802501c20a1c00d402d8012009406980810136039c0b2812307be187c156871f0175002600480250059002600587d90026002405940038242000a07ad533000503ce5f7800281db254c00140e982da000a073c1770005039612580028123024400140e388d2000a070c141000503760f8800281b7123400140d982de000a06ac1dd0005034e40a800281a3411c00140cf8ec6000a066d1890005032e197800280e701cc00140c99086000a063c413000503161928002818711ec00140c181fa000a05fcd2d000501f603e8002817b10e400140bba242000a04fc09f000502e607a8002816f4f9c00140b5877e000a057d2250005029e8f9800281474a2c001409998a2000a04bcb7f000502568b68002811f39d400140899142000a043cb6f000502161ac800281070354001408181a6000a03fc305000501ee183800280ef0f04001406f876e000a036c1ed000501360f28002809707ac001404586b6000a01dc35d000500e6001800b00e6552c959402580760094022800b007e035c04a803b004a001c005801702f200e48bb81888077009400380450076012c36680a70fb2002c05b871f052d012e00b803b004a02640018177050e4aca023c00305ba03f41f28468808b000c1b980448077000c01d80250282026c0238ebb13e1011e0018007001600940a08039159e0ada01dc003004a001c005814100722b3c4a7403980062e5c16e40258016009401580df007e025a015c0170c46001c41680a2804b000c015800b002e070c0128b7307ba09647178018805700940ec954b0016004c04c4025802e00e4001800b00e60094015803b0caa517201dc6d10bba2954515833b183100966e780248073000c00b800b00e612e4085830f017235bcaa68e2300da0c5c3f68b731b3a19841cb909b052a00ec16240238386008c66f402b8006002c0398014804b000c005807303861fca011d2d70da206ba00bc3b9000d002e001800b000e0edc01c956b26c2051400b802b00de0f3a005c0030072001c1db956b004600949b0800a802f000c1b783b707f22dfc0798445036a04541c9801707720c1c0b080c48073000c003803926c2011c096804c808f000c003803926c200ac49b80ca8073000c003936101ea076201ac08f10750096001800726c20a1a00ecc970239006eaa292b2802b29dc3688a74801701d40fb4007800e005400e8acf00720094005804700ee006c01a81f68037001c00a801d00362b3a01cc007002a00740058038808f29641a889fc807300fc12a8351058100960038015003a2b3c012803e803b002c00e8047075e000c0038015003a014c1618038808f000c0038015003a014c196803903d64f9c161949703ae20dc06a804b00fa09fc07c4039800e005400e800b04aa0d4c12e401d800e005401c8f53001608d400e833b14561dbc1c240398006002c01c80470282551400a8049817207da023c039001600b601682048073000c00a8013102a01440e18038804f1b5c90e401f93e20d544ea4015804e007c10b80070016005402480a903aa2be490e40278006007c00a800b000e009c015804700f6325c4f7833f144101ee9ff89f0808f28bc19f89fc804f011c00f80150016001c196802700a2016e02d81f700ef020c90e405b954e29ec0418dce804f000c7ff8ccf01f60c7c1bd816707ba009c0c8404993c20d544fe40478016005411b801f008e085c0d240478016005411b8077003e002c1328003000e0cb40158fff01f60c7c1ee802791ee30f200fc027000e0054023801f0fb2002c024805b0862176202dc003000e002c00a8047004e012402881d51e320c2c4fc404980060cb47b68f710ec60124218818303a9012602d8020804f005400380470016009c11b801f03aa0cd42f590d513b9011e00580490052011c13c8124808f00540058047009200a402884328093002c00a80470862012403bc051034901260018007065a090a023c0c90005005600580070092005402387d900ee01ecaa2834e80f735b40014077841a0d0412e401580060124005814500fe55140c1807b292e018c8f98015027607dc02ac487042a01da00ac00300f6525c8f993e7009201fc0c1800b2a8a359405d8085260207dc05d800b00aa0f941d983c3002901ee024807f030601ea03fc00305860124005810d04ba17ac0d2407b801601fa024c00300f6002c07a95450102205402440818006002c07a95450476179c0d2407b8006002c07a954500f60144040881503ed0206001807b00a2002c07a807faa8a069203dc003001603d4aa2807b00d607da033c0810005012603781f6808f06241a0814a803f035c1aa814a8017002c00f8047020a001a023c00700f2011c033804880f305e419d818880cf001c567832d00890126003831105760cec51580791451011e003805300262b3a01ad1ab0b960c341a889f0803f002c003801f006a00fe0bc835101ad)))) (q (q (ReplayFast.packedGroup 5 0x14348815280130ee4004800303de05341f6811701e200da004c003000a0024097862d038600d2004c00303de071c08b80090006045c08781690daa070c0e380f102a600048f7800d0ab1002600180850012002c03080f102a6519c061400b8006043c09e86d3061e042c0358187027206540184009810a02e402f40078006057a002c13f000700140018009000e002c0a581250dae1b7c09a80d7011e00740bc8c5f028d002e00280030016004c00a801b01ee006400b87d900120bf4a8880b1016d0066ac68002802b004c0058009002a0e7c15e40158026002c3ec8009002a539ca8880030d9a022c0024015800a001c06580090016085c44d8013800a002c00980090065002e00280030016005400c95450552006a00cc00b0fb200140018009000e00741cf809d00e9005600280030d9a002400380bf00ee020c074808b0036242403a400b8fb2001400186cd0012001c047801b00ea492402e8f6d0139001600580030032001401180148033000c06f86d10249001600f801905ee000c0048004803f002c00c80032a964074086801f0386000c004951101560e2200fc5ef00061b340038045001e02d420180110286159c6f985510f6e085407740198006552c80e810d03861b340048007013e0354033800b01ba15a403e835f00a2039400380d5013e01bc00483f90112359474182630725000e00b8003000e367c41681c88007000c4a78019002600241cf804900a5004e19680090132001c037808f00f63db404b917b283e0242001c01f129e0cb400c8009000e000c1cf80530096024c05b809501064c3402a4003929e005c00f85850032002400387ed011e3db41fc80030016004c9ea8eea803f253c3ec80190012001c00e8f6d073e025c3b0926d069d004e0168a8880070024003806f011e021404b80cd010e036c03f8013003e033c8b7804d01b2000c0a286c4803f01a40368094803b012c37e80f3125a1d8404180ae803300ac00482850349004e004801f05e5002e41680068013009c00e800902360064005801300f2076c407809b0baa047200ec009002e002c00c801300f2039c56840198012004c00580790085004e004800b0072004c01d80a90032002401c80130076051c012813501c2007201dc025001204d4005817901a6026c06b8caf023900e6004871f002607140128009026a001c06080470136038c08e86550119004e004800b0386004c00c8009004a051c0e1803903f609aa01cc0090016009406f8d6f133e08ea009c1c30012002c0098019807e3c3a009c0090016004c0398018805b2a1420b8a86804f0094086954501c2006e01380708013) (ReplayFast.packedGroup 4 0x40088009001d0046001800d038e00bc0028003000e1cfc063800d000204bc3138575015207bc32a8009027a176c17e85890162117406880f5048e000c0f781c7010a03344e280a709fe07840e9803c8013000c002812f0c4e02a437d8b97018a1254051845d042e1422000c001001a071c6ce400180060004004815d03de0a2c00640098006001c39f926d001a045c004800f800604e4330857b1f2204f2004c00303de00340038057005205340048128801b0ee400181ef001a05740e38d9b0006049a006c003039e000c0788001000e07bc02780a48017000c00291a1025d00260018007018e05a419e811704060d92003c00d000e000c09c882d0879001e0028003001205740058169021e045c1008741001a20b4001811702a606a4001800502a6045c0e18cdf000a001c3198631083213dc32e878a8017000c002800d021e003c311882d0015003e0018009001a003c0f3882d00060a72007c003000a0034004815d03860114007840300220f0c009812f01d618b466f40138006003408b810f038e20b46f98153000204f436990db193d0036001800902ba07bc006800304a10036001800503de070c0ae921b01e1002600280030012043c311800b105a00240018117038e367400181ef0caa1e04001810f000a001c056400b8006)) (q (ReplayFast.packedGroup 3 0x1dbc006800902ba024c0b482e905661e540008003000a121438f842b01ea0344064817e801b000400181c08013001c00181171c26000c0038005022e002409e80f10017394c0a94009800e000c08b876f038e367400480f100020014001842b0015002600380030012053408b876f02fe000400181c1090a045c0e382e1004217bc1c5816901da3cbc1018e4f041500260038001000605140e081170ede071c03180cf001200341198858801b000465c80648013000c00381170ede00840bf40078002000c0a44001800600340e3802f105a000c002800d000202a40978627044a000c00681c7005e000c08b8007001a) (q (ReplayFast.packedGroup 1 0x45c000813d001a07bc416800a801b001c00181170ede071c00484508003003400280030152002409780a1234200040018041000900360038003022e) (ReplayFast.packedGroup 0 0xc003800900024b4c08b81e71771000600280070006))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1463 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h48 h63 h64 h112 h115 h122 h123 h125 h127 h181
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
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
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2464817 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3052,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z905,Z4046,Z905,Z905⟩,Z1566,Z2269⟩,⟨⟨(R u71 Z310 71),Z3328,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1100 70),Z4123,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1730,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z516,Z3901,Z516,Z516⟩,Z1309,Z1889,Z2688⟩,⟨⟨(R u70 Z677 70),Z3973,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1422,(R u57 Z2081 57),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3103 u123 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z953,Z4065,Z953,Z953⟩,(R (R Z1612 u64 64) u160 160),(R u48 Z2330 48)⟩,⟨⟨(R u1 Z376 1),Z3390,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1150 71),Z4150,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1760,(R Z2562 u178 178)⟩,⟨⟨(R Z552 u140 140),Z3917,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1365,(R u70 Z1944 70),Z2754⟩,⟨⟨(R u71 Z732 71),Z3991,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1488,(R (R Z2168 u105 105) u122 122),Z2890⟩⟩,⟨⟨⟨Z161,(R (R Z3184 u64 64) u190 190),Z161,Z161⟩,⟨Z987,(R Z4084 u115 115),Z987,Z987⟩,Z1633,Z2365⟩,⟨⟨Z443,Z3546,Z443,Z443⟩,Z1198,Z1805,Z2601⟩,⟨⟨Z574,Z3935,Z574,Z574⟩,Z1385,(R u71 Z1991 71),Z2781⟩,⟨⟨(R u1 Z806 1),Z4009,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1513,(R Z2221 u123 123),Z2911⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R u63 Z3236 63) u64 64) u191 191),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1051 u69 69),Z4103,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1695,(R u63 Z2394 63)⟩,⟨⟨Z478,Z3670,Z478,Z478⟩,(R u57 Z1232 57),Z1839,Z2657⟩,⟨⟨(R Z628 u69 69),Z3955,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1406,Z2034,Z2801⟩,⟨⟨Z876,Z4028,Z876,Z876⟩,(R u63 Z1538 63),Z2237,(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3075 u64 64) u188 188),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z916,Z4051,Z916,Z916⟩,(R Z1583 u127 127),(R Z2275 u112 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3359,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1116 7),Z4128,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1741,(R u57 Z2493 57)⟩,⟨⟨Z526,Z3905,Z526,Z526⟩,(R (R Z1319 u89 89) u122 122),(R Z1901 u69 69),Z2692⟩,⟨⟨(R u7 Z703 7),Z3979,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1431,(R Z2138 u170 170),(R (R Z2853 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u125 (R u121 Z3138 121) 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z965,Z4070,Z965,Z965⟩,Z1616,Z2339⟩,⟨⟨(R u65 Z396 65),Z3425,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1158,(R Z4155 u115 115),Z1158,Z1158⟩,Z1773,(R Z2567 u178 178)⟩,⟨⟨Z556,Z3921,Z556,Z556⟩,(R Z1373 u123 123),(R u70 Z1950 70),Z2760⟩,⟨⟨(R u48 Z752 48),Z3995,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1493,Z2181,Z2898⟩⟩,⟨⟨⟨Z188,(R u125 Z3192 125),Z188,Z188⟩,⟨Z992,Z4088,Z992,Z992⟩,Z1637,(R Z2377 u112 112)⟩,⟨⟨Z453,Z3585,Z453,Z453⟩,Z1207,(R Z1821 u164 164),(R Z2619 u179 179)⟩,⟨⟨Z578,Z3943,Z578,Z578⟩,Z1389,(R u71 Z1999 71),Z2785⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4015,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1520,Z2225,(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3305,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1056 u69 69),Z4108,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1704,(R u63 Z2401 63)⟩,⟨⟨Z490,Z3773,Z490,Z490⟩,Z1269,Z1848,Z2661⟩,⟨⟨(R u6 Z647 6),Z3959,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1410,Z2049,Z2807⟩,⟨⟨Z884,Z4033,Z884,Z884⟩,(R u63 Z1543 63),(R u48 Z2241 48),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3095,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,Z4056,Z929,Z929⟩,Z1587,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3376,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1127 7),(R Z4134 u115 115),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1745,(R u57 Z2502 57)⟩,⟨⟨Z533,Z3909,Z533,Z533⟩,Z1327,(R u6 Z1921 6),(R Z2696 u115 115)⟩,⟨⟨(R u71 Z717 71),Z3983,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u125 Z1463 125),(R Z2143 u170 170),Z2865⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u125 Z3155 125) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z973 u148 148),Z4074,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1620,(R u48 Z2343 48)⟩,⟨⟨Z421,Z3446,Z421,Z421⟩,⟨Z1176,Z4160,Z1176,Z1176⟩,(R Z1795 u115 115),Z2586⟩,⟨⟨Z562,(R Z3927 u115 115),Z562,Z562⟩,Z1377,(R u7 Z1965 7),Z2765⟩,⟨⟨Z766,Z4001,Z766,Z766⟩,Z1499,(R Z2195 u171 171),Z2902⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3199,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z999,Z4093,Z999,Z999⟩,(R u1 Z1644 1),Z2382⟩,⟨⟨Z460,Z3633,Z460,Z460⟩,Z1214,Z1827,Z2649⟩,⟨⟨(R Z602 u5 5),Z3947,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1393,(R u71 Z2004 71),Z2790⟩,⟨⟨Z854,Z4019,Z854,Z854⟩,Z1526,(R u48 Z2229 48),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3314 u112 112) u127 127),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1074 6),Z4113,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1716,(R (R Z2431 u112 112) u127 127)⟩,⟨⟨Z500,Z3854,Z500,Z500⟩,Z1281,Z1852,Z2665⟩,⟨⟨(R u70 Z661 70),Z3965,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1414,(R Z2063 u112 112),Z2812⟩,⟨⟨Z894,Z4037,Z894,Z894⟩,(R u63 Z1550 63),Z2252,(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3099 u122 122) u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z949 u115 115),Z4060,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1601,(R u125 Z2316 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3384,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1142 71),Z4138,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1749,Z2541⟩,⟨⟨Z539,Z3913,Z539,Z539⟩,(R Z1347 u155 155),(R u70 Z1935 70),Z2707⟩,⟨⟨(R u71 Z726 71),Z3987,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1484,Z2161,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3178,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z978,Z4079,Z978,Z978⟩,Z1626,Z2360⟩,⟨⟨Z433,Z3501,Z433,Z433⟩,Z1187,Z1799,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z566,Z3931,Z566,Z566⟩,Z1381,(R u7 Z1976 7),Z2770⟩,⟨⟨(R Z787 u112 112),Z4005,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1509,Z2214,Z2907⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1003,Z4098,Z1003,Z1003⟩,(R u65 Z1679 65),(R u63 (R u48 Z2388 48) 63)⟩,⟨⟨Z469,Z3644,Z469,Z469⟩,(R u57 Z1225 57),Z1834,Z2653⟩,⟨⟨Z613,Z3951,Z613,Z613⟩,Z1402,(R u48 Z2019 48),Z2794⟩,⟨⟨Z863,Z4023,Z863,Z863⟩,Z1531,Z2233,(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3319,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1091 70),Z4118,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1722,(R u48 Z2439 48)⟩,⟨⟨Z507,Z3896,Z507,Z507⟩,(R Z1293 u154 154),Z1879,Z2684⟩,⟨⟨(R u70 Z670 70),Z3969,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1418,(R u57 Z2074 57),(R u63 Z2817 63)⟩,⟨⟨Z898,(R Z4042 u115 115),Z898,Z898⟩,Z1561,Z2259,(R u63 (R u57 Z3012 57) 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3072,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z907,Z4048,Z907,Z907⟩,Z1571,(R Z2271 u112 112)⟩,⟨⟨(R u71 Z311 71),Z3351,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1102 70),Z4125,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1731,(R (R (R u48 Z2460 48) u64 64) u176 176)⟩,⟨⟨Z519,Z3902,Z519,Z519⟩,Z1312,Z1890,Z2689⟩,⟨⟨(R u70 Z679 70),Z3974,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1426,(R u57 Z2083 57),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3104 u122 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z957,Z4066,Z957,Z957⟩,(R (R Z1613 u64 64) u160 160),(R u48 Z2332 48)⟩,⟨⟨(R u1 Z377 1),Z3413,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1153 71),Z4151,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1763,(R Z2563 u178 178)⟩,⟨⟨(R Z553 u140 140),Z3918,(R Z553 u140 140),(R Z553 u140 140)⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1946 70),Z2755⟩,⟨⟨Z739,Z3992,Z739,Z739⟩,Z1490,(R Z2169 u122 122),Z2892⟩⟩,⟨⟨⟨Z163,(R u125 Z3186 125),Z163,Z163⟩,⟨Z988,Z4085,Z988,Z988⟩,Z1634,Z2372⟩,⟨⟨Z448,Z3550,Z448,Z448⟩,Z1200,Z1811,(R Z2615 u179 179)⟩,⟨⟨Z575,Z3936,Z575,Z575⟩,Z1386,(R u71 Z1993 71),Z2782⟩,⟨⟨(R u65 Z821 65),Z4010,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1514,(R (R Z2222 u105 105) u123 123),(R u57 Z2914 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R u63 (R Z3237 u61 61) 63) u191 191),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1053 u69 69),Z4104,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1696,(R u63 Z2396 63)⟩,⟨⟨Z480,Z3689,Z480,Z480⟩,(R u57 Z1234 57),Z1841,Z2658⟩,⟨⟨Z633,Z3956,Z633,Z633⟩,Z1407,Z2038,Z2803⟩,⟨⟨Z878,Z4029,Z878,Z878⟩,Z1539,Z2238,(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3076 u188 188),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z919,Z4052,Z919,Z919⟩,(R Z1584 u127 127),Z2276⟩,⟨⟨Z315,Z3372,Z315,Z315⟩,⟨(R u7 Z1118 7),Z4129,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1742,(R u57 Z2496 57)⟩,⟨⟨Z527,Z3906,Z527,Z527⟩,(R (R Z1320 u89 89) u122 122),(R Z1902 u69 69),Z2693⟩,⟨⟨(R u7 Z704 7),Z3980,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1450 u61 61) u157 157),(R Z2139 u170 170),(R (R Z2854 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u125 (R u121 Z3148 121) 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z966,(R Z4071 u115 115),Z966,Z966⟩,Z1617,(R u48 Z2340 48)⟩,⟨⟨(R u65 Z399 65),Z3427,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1163,(R Z4156 u115 115),Z1163,Z1163⟩,Z1774,Z2579⟩,⟨⟨Z557,Z3922,Z557,Z557⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1951 70),Z2761⟩,⟨⟨(R u48 Z755 48),Z3996,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1494,(R Z2191 u171 171),Z2899⟩⟩,⟨⟨⟨Z189,(R u125 Z3193 125),Z189,Z189⟩,⟨Z993,Z4090,Z993,Z993⟩,Z1638,(R Z2378 u112 112)⟩,⟨⟨Z454,Z3602,Z454,Z454⟩,Z1210,(R Z1823 u164 164),(R Z2620 u179 179)⟩,⟨⟨Z579,Z3944,Z579,Z579⟩,Z1390,(R u71 Z2000 71),Z2786⟩,⟨⟨Z845,Z4016,Z845,Z845⟩,Z1522,Z2226,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3308,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1057,Z4109,Z1057,Z1057⟩,Z1705,Z2419⟩,⟨⟨Z493,Z3797,Z493,Z493⟩,Z1270,Z1849,Z2662⟩,⟨⟨(R u6 Z648 6),Z3960,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1411,(R Z2059 u112 112),(R u63 Z2808 63)⟩,⟨⟨Z886,Z4034,Z886,Z886⟩,(R u63 Z1544 63),(R u48 Z2242 48),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3096,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,(R Z4057 u115 115),Z935,Z935⟩,Z1588,(R u125 Z2305 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3378,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1129 7),Z4135,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1746,(R u57 Z2503 57)⟩,⟨⟨Z534,Z3910,Z534,Z534⟩,(R Z1344 u155 155),(R u6 Z1923 6),(R Z2697 u115 115)⟩,⟨⟨(R u71 Z720 71),Z3984,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1475 u89 89),Z2154,(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3158,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z975 u148 148),Z4075,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1622,(R u48 Z2345 48)⟩,⟨⟨Z424,Z3469,Z424,Z424⟩,⟨Z1181,Z4162,Z1181,Z1181⟩,(R Z1796 u115 115),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z563,(R Z3928 u115 115),Z563,Z563⟩,Z1378,(R u7 Z1967 7),Z2766⟩,⟨⟨Z768,Z4002,Z768,Z768⟩,Z1500,(R Z2196 u171 171),Z2903⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3200,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1000,Z4095,Z1000,Z1000⟩,(R u1 Z1649 1),(R u48 Z2383 48)⟩,⟨⟨Z463,Z3635,Z463,Z463⟩,Z1215,Z1828,Z2650⟩,⟨⟨Z607,Z3948,Z607,Z607⟩,Z1394,Z2005,Z2791⟩,⟨⟨Z856,Z4020,Z856,Z856⟩,Z1528,(R u48 Z2230 48),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3315 u112 112) u127 127),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1077 6),Z4114,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1718,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨Z503,Z3866,Z503,Z503⟩,(R Z1290 u154 154),Z1860,Z2666⟩,⟨⟨(R u70 Z664 70),Z3966,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1415,(R u57 Z2067 57),Z2813⟩,⟨⟨Z895,Z4038,Z895,Z895⟩,(R u63 Z1552 63),Z2253,(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3100 u122 122) u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z950 u115 115),Z4061,(R Z950 u115 115),(R Z950 u115 115)⟩,(R Z1608 u160 160),(R u125 Z2318 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3385,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1144 71),(R Z4147 u115 115),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1751,Z2553⟩,⟨⟨(R Z549 u140 140),Z3914,(R Z549 u140 140),(R Z549 u140 140)⟩,Z1353,(R u70 Z1938 70),(R u125 Z2734 125)⟩,⟨⟨(R u71 Z727 71),Z3988,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1485,(R (R Z2164 u105 105) u122 122),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3179 u61 61) u64 64) u190 190),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z981,Z4080,Z981,Z981⟩,Z1627,Z2361⟩,⟨⟨Z434,Z3517,Z434,Z434⟩,Z1189,Z1800,(R Z2593 u122 122)⟩,⟨⟨Z567,Z3932,Z567,Z567⟩,Z1382,(R u7 Z1977 7),Z2771⟩,⟨⟨(R Z789 u112 112),Z4006,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1510,(R (R Z2217 u105 105) u123 123),Z2908⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1027 u5 5),Z4099,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1687 u105 105) u113 113),(R u48 Z2389 48)⟩,⟨⟨Z472,Z3651,Z472,Z472⟩,(R u57 Z1226 57),Z1835,Z2654⟩,⟨⟨Z619,Z3952,Z619,Z619⟩,Z1403,(R u48 Z2022 48),Z2796⟩,⟨⟨Z872,Z4025,Z872,Z872⟩,Z1532,(R u48 Z2234 48),(R u57 Z2948 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3320,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1093 70),Z4119,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1724,(R u48 Z2440 48)⟩,⟨⟨Z510,Z3897,Z510,Z510⟩,(R Z1294 u154 154),Z1880,Z2685⟩,⟨⟨(R u70 Z673 70),Z3970,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1419,(R u57 Z2076 57),Z2819⟩,⟨⟨Z900,Z4043,Z900,Z900⟩,Z1562,Z2263,(R u57 Z3013 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3073 u64 64) u188 188),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z911,Z4049,Z911,Z911⟩,Z1572,(R Z2272 u112 112)⟩,⟨⟨(R u71 Z312 71),Z3352,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1103 70),(R Z4126 u115 115),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1733,(R (R (R u48 Z2461 48) u64 64) u176 176)⟩,⟨⟨Z521,Z3903,Z521,Z521⟩,(R (R Z1317 u89 89) u122 122),Z1892,Z2690⟩,⟨⟨(R u7 Z694 7),Z3975,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1427,Z2117,Z2835⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u125 (R u121 Z3136 121) 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z958,Z4067,Z958,Z958⟩,Z1614,(R u48 Z2333 48)⟩,⟨⟨(R u1 Z379 1),Z3417,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1155 71),(R Z4153 u115 115),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1768,(R Z2564 u178 178)⟩,⟨⟨Z554,Z3919,Z554,Z554⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1947 70),Z2758⟩,⟨⟨(R u48 Z746 48),Z3993,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1491,Z2170,Z2896⟩⟩,⟨⟨⟨Z164,(R u125 Z3187 125),Z164,Z164⟩,⟨Z989,Z4086,Z989,Z989⟩,Z1635,Z2374⟩,⟨⟨Z450,Z3553,Z450,Z450⟩,Z1202,Z1813,(R Z2616 u179 179)⟩,⟨⟨Z576,Z3940,Z576,Z576⟩,Z1387,(R u71 Z1994 71),Z2783⟩,⟨⟨(R u65 Z824 65),Z4011,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1518,Z2223,(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3301,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1054 u69 69),Z4106,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1698,(R u63 Z2398 63)⟩,⟨⟨Z481,Z3690,Z481,Z481⟩,(R u57 Z1235 57),Z1846,Z2659⟩,⟨⟨(R u6 Z635 6),Z3957,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1408,Z2040,Z2804⟩,⟨⟨Z880,Z4030,Z880,Z880⟩,Z1540,Z2239,(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3077 u64 64) u188 188),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,Z4053,Z925,Z925⟩,(R Z1585 u127 127),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3373,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1120 7),Z4130,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1743,(R u57 Z2497 57)⟩,⟨⟨Z528,Z3907,Z528,Z528⟩,(R Z1321 u122 122),(R u6 Z1918 6),(R Z2694 u115 115)⟩,⟨⟨(R u7 Z706 7),Z3981,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1451 u61 61) u157 157),(R Z2140 u170 170),(R (R Z2858 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u125 (R u121 Z3149 121) 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z967,Z4072,Z967,Z967⟩,Z1618,(R u48 Z2341 48)⟩,⟨⟨(R u65 Z405 65),Z3441,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1170,Z4158,Z1170,Z1170⟩,Z1777,Z2580⟩,⟨⟨Z558,Z3925,Z558,Z558⟩,Z1375,Z1952,Z2762⟩,⟨⟨(R u48 Z758 48),Z3997,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1496,(R Z2193 u171 171),Z2900⟩⟩,⟨⟨⟨Z190,(R u125 Z3194 125),Z190,Z190⟩,⟨Z995,Z4091,Z995,Z995⟩,Z1639,(R Z2379 u112 112)⟩,⟨⟨Z457,Z3610,Z457,Z457⟩,Z1212,(R Z1824 u164 164),Z2647⟩,⟨⟨Z590,Z3945,Z590,Z590⟩,Z1391,(R u71 Z2002 71),Z2787⟩,⟨⟨Z847,Z4017,Z847,Z847⟩,Z1523,Z2227,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3311 u112 112) u127 127),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1069 6),Z4110,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1707,Z2421⟩,⟨⟨Z495,Z3817,Z495,Z495⟩,Z1272,Z1850,Z2663⟩,⟨⟨(R u6 Z650 6),Z3961,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1412,(R Z2061 u112 112),Z2810⟩,⟨⟨Z889,Z4035,Z889,Z889⟩,(R u63 Z1547 63),Z2243,(R u63 (R u57 Z3000 57) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3097,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z947 u115 115),Z4058,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1589,(R u125 Z2310 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3380,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1130 7),Z4136,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1747,(R u57 Z2505 57)⟩,⟨⟨Z535,Z3911,Z535,Z535⟩,(R Z1345 u155 155),(R u6 Z1924 6),(R Z2698 u115 115)⟩,⟨⟨(R u71 Z721 71),Z3985,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,Z2156,(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3175,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z976 u148 148),Z4077,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1623,Z2346⟩,⟨⟨Z425,Z3470,Z425,Z425⟩,⟨Z1184,Z4163,Z1184,Z1184⟩,(R Z1797 u115 115),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z564,Z3929,Z564,Z564⟩,Z1379,(R u7 Z1968 7),Z2767⟩,⟨⟨Z771,(R Z4003 u115 115),Z771,Z771⟩,Z1502,Z2203,Z2904⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3210 u122 122),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1001,(R Z4096 u115 115),Z1001,Z1001⟩,(R u65 Z1670 65),(R u63 (R u48 Z2385 48) 63)⟩,⟨⟨Z466,Z3641,Z466,Z466⟩,(R u57 Z1220 57),Z1830,Z2651⟩,⟨⟨Z610,Z3949,Z610,Z610⟩,Z1395,Z2011,Z2792⟩,⟨⟨Z858,Z4021,Z858,Z858⟩,Z1529,Z2231,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3317,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1086 70),Z4116,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1720,(R (R Z2433 u112 112) u127 127)⟩,⟨⟨Z504,Z3868,Z504,Z504⟩,(R Z1291 u154 154),Z1869,Z2667⟩,⟨⟨(R u70 Z667 70),(R Z3967 u115 115),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1416,(R u57 Z2070 57),(R u63 Z2814 63)⟩,⟨⟨Z896,Z4039,Z896,Z896⟩,(R u63 Z1553 63),Z2257,(R u63 (R u57 Z3010 57) 63)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3101 u122 122) u123 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z951,Z4063,Z951,Z951⟩,(R (R Z1609 u64 64) u160 160),(R Z2324 u105 105)⟩,⟨⟨(R u1 Z370 1),Z3386,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1146 71),Z4148,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1752,Z2557⟩,⟨⟨(R Z550 u140 140),Z3915,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1354,(R u70 Z1940 70),(R Z2749 u113 113)⟩,⟨⟨(R u71 Z729 71),Z3989,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1486,(R (R Z2166 u105 105) u122 122),Z2886⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3180 u61 61) u64 64) u190 190),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z984,Z4081,Z984,Z984⟩,Z1628,Z2362⟩,⟨⟨Z437,Z3519,Z437,Z437⟩,Z1194,Z1801,Z2595⟩,⟨⟨Z568,Z3933,Z568,Z568⟩,Z1383,(R u7 Z1978 7),Z2779⟩,⟨⟨(R Z790 u112 112),Z4007,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1511,(R (R Z2219 u105 105) u123 123),Z2909⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1031,Z4100,Z1031,Z1031⟩,Z1693,(R u63 (R u48 Z2390 48) 63)⟩,⟨⟨Z474,Z3661,Z474,Z474⟩,(R u57 Z1229 57),Z1836,Z2655⟩,⟨⟨Z625,Z3953,Z625,Z625⟩,Z1404,(R u48 Z2025 48),Z2797⟩,⟨⟨Z873,(R Z4026 u115 115),Z873,Z873⟩,Z1534,(R u48 Z2235 48),(R u57 Z2949 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3321,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1095 70),Z4120,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1725,(R (R (R u48 Z2456 48) u64 64) u176 176)⟩,⟨⟨Z512,Z3899,Z512,Z512⟩,(R Z1295 u154 154),Z1883,Z2686⟩,⟨⟨(R u70 Z674 70),Z3971,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1420,(R u57 Z2078 57),(R u63 Z2820 63)⟩,⟨⟨Z902,Z4044,Z902,Z902⟩,Z1563,Z2264,(R u57 Z3014 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3074 u64 64) u188 188),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z913,Z4050,Z913,Z913⟩,(R Z1582 u127 127),(R Z2274 u112 112)⟩,⟨⟨(R u71 Z313 71),Z3353,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1105,Z4127,Z1105,Z1105⟩,Z1736,(R u57 Z2490 57)⟩,⟨⟨Z522,Z3904,Z522,Z522⟩,(R (R Z1318 u89 89) u122 122),Z1895,Z2691⟩,⟨⟨(R u7 Z695 7),Z3976,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1428,Z2126,Z2836⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u125 (R u121 Z3137 121) 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z963,Z4068,Z963,Z963⟩,Z1615,Z2335⟩,⟨⟨(R u1 Z383 1),Z3424,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1156 71),(R Z4154 u115 115),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1769,(R Z2565 u178 178)⟩,⟨⟨Z555,Z3920,Z555,Z555⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1949 70),Z2759⟩,⟨⟨Z751,Z3994,Z751,Z751⟩,Z1492,Z2175,Z2897⟩⟩,⟨⟨⟨Z187,(R u125 Z3188 125),Z187,Z187⟩,⟨Z990,Z4087,Z990,Z990⟩,Z1636,(R Z2376 u112 112)⟩,⟨⟨Z451,Z3582,Z451,Z451⟩,Z1204,(R Z1820 u164 164),(R Z2618 u179 179)⟩,⟨⟨Z577,Z3942,Z577,Z577⟩,Z1388,(R u71 Z1997 71),Z2784⟩,⟨⟨(R u65 Z830 65),Z4012,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1519,(R u48 Z2224 48),(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3303,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1055 u69 69),(R Z4107 u115 115),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1701,(R u63 Z2399 63)⟩,⟨⟨Z484,Z3756,Z484,Z484⟩,Z1237,Z1847,Z2660⟩,⟨⟨(R u6 Z644 6),Z3958,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1409,Z2043,Z2806⟩,⟨⟨Z882,Z4032,Z882,Z882⟩,(R u63 Z1541 63),(R u48 Z2240 48),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3078 u64 64) u188 188),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z4054,Z926,Z926⟩,(R Z1586 u127 127),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3375,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1126 7),Z4133,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1744,(R u57 Z2499 57)⟩,⟨⟨Z532,Z3908,Z532,Z532⟩,Z1322,(R u6 Z1920 6),(R Z2695 u115 115)⟩,⟨⟨(R u71 Z714 71),Z3982,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1453 u61 61) u157 157),(R Z2141 u170 170),Z2859⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u125 (R u121 Z3150 121) 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z972 u148 148),Z4073,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1619,(R u48 Z2342 48)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3443,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1172,Z4159,Z1172,Z1172⟩,Z1783,Z2583⟩,⟨⟨Z560,Z3926,Z560,Z560⟩,Z1376,Z1958,Z2764⟩,⟨⟨Z760,Z3998,Z760,Z760⟩,Z1497,(R Z2194 u171 171),Z2901⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3198,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z998,Z4092,Z998,Z998⟩,Z1640,(R Z2381 u112 112)⟩,⟨⟨Z459,Z3613,Z459,Z459⟩,Z1213,(R Z1825 u164 164),Z2648⟩,⟨⟨(R Z601 u5 5),Z3946,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1392,(R u71 Z2003 71),Z2788⟩,⟨⟨Z849,Z4018,Z849,Z849⟩,Z1525,(R u48 Z2228 48),(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3313 u112 112) u127 127),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1073 6),Z4111,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1710,(R (R Z2429 u112 112) u127 127)⟩,⟨⟨Z496,Z3823,Z496,Z496⟩,Z1274,Z1851,Z2664⟩,⟨⟨(R u6 Z651 6),Z3962,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1413,(R Z2062 u112 112),(R u63 Z2811 63)⟩,⟨⟨Z892,Z4036,Z892,Z892⟩,(R u63 Z1549 63),Z2251,(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3098,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z948 u115 115),Z4059,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1590,(R u125 Z2312 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3382,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1139 71),Z4137,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1748,Z2511⟩,⟨⟨Z537,Z3912,Z537,Z537⟩,(R Z1346 u155 155),(R u6 Z1925 6),Z2700⟩,⟨⟨(R u71 Z723 71),Z3986,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1482,Z2158,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3176,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z977 u148 148),Z4078,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1624,Z2348⟩,⟨⟨Z431,Z3472,Z431,Z431⟩,⟨Z1186,Z4165,Z1186,Z1186⟩,(R Z1798 u115 115),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z565,Z3930,Z565,Z565⟩,Z1380,(R u7 Z1973 7),Z2768⟩,⟨⟨Z777,(R Z4004 u115 115),Z777,Z777⟩,Z1508,Z2205,Z2906⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u63 Z3231 63),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1002,Z4097,Z1002,Z1002⟩,(R u65 Z1673 65),(R u48 Z2387 48)⟩,⟨⟨Z468,Z3642,Z468,Z468⟩,(R u57 Z1223 57),Z1833,Z2652⟩,⟨⟨Z612,Z3950,Z612,Z612⟩,Z1400,(R u48 Z2016 48),Z2793⟩,⟨⟨Z860,Z4022,Z860,Z860⟩,Z1530,Z2232,(R (R (R u57 Z2929 57) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3318,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1089 70),(R Z4117 u115 115),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1721,(R u48 Z2436 48)⟩,⟨⟨Z506,Z3895,Z506,Z506⟩,(R Z1292 u154 154),(R Z1875 u5 5),Z2673⟩,⟨⟨(R u70 Z668 70),(R Z3968 u115 115),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1417,(R u57 Z2072 57),(R u63 Z2815 63)⟩,⟨⟨Z897,Z4041,Z897,Z897⟩,Z1555,Z2258,(R u63 (R u57 Z3011 57) 63)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3102 u122 122) u123 123),Z35,Z35⟩,⟨Z952,Z4064,Z952,Z952⟩,(R (R Z1610 u64 64) u160 160),Z2329⟩,⟨⟨(R u1 Z373 1),Z3388,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1148 71),Z4149,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1754,Z2560⟩,⟨⟨(R Z551 u140 140),Z3916,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1356,(R u70 Z1941 70),Z2753⟩,⟨⟨(R u71 Z730 71),Z3990,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1487,(R (R Z2167 u105 105) u122 122),Z2887⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3181 u61 61) u64 64) u190 190),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z986,Z4083,Z986,Z986⟩,Z1629,Z2363⟩,⟨⟨Z440,Z3545,Z440,Z440⟩,Z1196,Z1803,Z2600⟩,⟨⟨Z569,Z3934,Z569,Z569⟩,Z1384,(R u71 Z1988 71),Z2780⟩,⟨⟨(R u1 Z795 1),Z4008,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1512,(R (R Z2220 u105 105) u123 123),Z2910⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1035,Z4102,Z1035,Z1035⟩,Z1694,(R u63 (R u48 Z2392 48) 63)⟩,⟨⟨Z477,Z3663,Z477,Z477⟩,(R u57 Z1231 57),Z1837,Z2656⟩,⟨⟨(R Z627 u69 69),Z3954,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1405,(R u48 Z2028 48),Z2800⟩,⟨⟨Z875,Z4027,Z875,Z875⟩,Z1535,(R u48 Z2236 48),(R u57 Z2950 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3322,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1097 70),Z4121,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1727,(R (R (R u48 Z2458 48) u64 64) u176 176)⟩,⟨⟨Z513,Z3900,Z513,Z513⟩,Z1307,Z1884,Z2687⟩,⟨⟨(R u70 Z676 70),Z3972,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1421,(R u57 Z2080 57),(R u63 Z2821 63)⟩,⟨⟨Z903,Z4045,Z903,Z903⟩,Z1565,Z2265,(R u57 Z3015 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464817 ok2464817)
