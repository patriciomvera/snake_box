import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3473749) (lf 548883) (lf 548883)) (lf 1941677) (lf 7449862223) (lf 61030076801099)) (node (node (lf 10256777031044749778962) (lf 3539325) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1499191) (lf 12617969311018801217558) (lf 132507192058031)) (node (node (lf 6375612447) (lf 131954281152576) (lf 6375612447) (lf 6375612447)) (lf 12819259563) (lf 14832844956) (lf 141303956283577)) (node (lf 56628540137507) (lf 1613893) (lf 9003074085041039229092) (lf 3293453))) (node (node (node (lf 385055) (lf 3318163) (lf 385055) (lf 385055)) (lf 16040452267) (lf 1728595) (lf 9224444023324234301610)) (node (node (lf 18143619768341) (lf 126454038577176) (lf 18143619768341) (lf 18143619768341)) (lf 855784546461073558) (lf 5973401685) (lf 1974385)) (node (node (lf 35736342749209) (lf 128657222615126) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956079) (lf 140202699579599) (lf 2056427)) (node (lf 1035927981128999074) (lf 5839118407) (lf 131407277777095) (lf 3195163))) (node (node (node (lf 10403111059) (lf 3195245) (lf 10403111059) (lf 10403111059)) (lf 132504104607919) (lf 14430134419) (lf 132507057873069)) (node (node (lf 7969822190145161560200) (lf 136350717116456) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279119913) (lf 136354006220952) (lf 9445818464106941382832)) (node (node (lf 15235063971) (lf 128658162139236) (lf 15235063971) (lf 15235063971)) (lf 17114325175) (lf 7181459491) (lf 1153061709118554334)) (node (lf 128104984289417) (lf 5973270537) (lf 7584161895) (lf 3457321))) (node (node (node (lf 117108525670547) (lf 3252619) (lf 117108525670547) (lf 117108525670547)) (lf 12148170899) (lf 121510599237781) (lf 69826572574767)) (node (node (lf 6241361947) (lf 117659958689846) (lf 6241361947) (lf 6241361947)) (lf 136902151184565) (lf 122610245001371) (lf 1126034062429536434)) (node (lf 10773348923201055662114) (lf 17248559289) (lf 13134568226422340206628) (lf 3227907)) (node (lf 15771984035) (lf 119860593516738) (lf 136904835916005) (lf 3522871)))) (node (node (node (node (lf 1597603) (lf 3408215) (lf 1597603) (lf 1597603)) (lf 7449485359) (lf 16040730831) (lf 13355938164705535279146)) (node (node (lf 118208171548823) (lf 3441023) (lf 118208171548823) (lf 118208171548823)) (lf 11437260579666835947542) (lf 119311441748167) (lf 131407411994831)) (node (node (lf 6375858207) (lf 119860995244116) (lf 6375858207) (lf 6375858207)) (lf 12013887643) (lf 69825364451415) (lf 141303956185273)) (node (lf 10847144912193109418018) (lf 5704884293) (lf 9003074085041038983332) (lf 3244303))) (node (node (node (lf 1695903) (lf 3391845) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 5704933395) (lf 62129722712165)) (node (node (lf 84628054252200188107194376) (lf 139648178307096) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 31339772813337) (lf 5973401625) (lf 13577312605488242360368)) (node (node (lf 88521290514584) (lf 1785946) (lf 88521290514584) (lf 88521290514584)) (lf 11732696719070564040734) (lf 1144036915530088606) (lf 3113052)) (node (lf 26940786663461) (lf 56630687948871) (lf 131407143297191) (lf 3244321))) (node (node (node (lf 14161240211) (lf 3309935) (lf 14161240211) (lf 14161240211)) (lf 864788446912544936) (lf 1744981) (lf 131957302050988)) (node (node (lf 87421711769747) (lf 116560312827956) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023577) (lf 52232909905995) (lf 679987)) (node (node (lf 12013887651) (lf 128658296356966) (lf 12013887651) (lf 12013887651)) (lf 140200551833759) (lf 15369789603) (lf 1148555359906676926)) (node (lf 8560118009301034123400) (lf 12101532535098593296452) (lf 7047274537) (lf 3211569))) (node (node (node (lf 117110136348821) (lf 3449251) (lf 117110136348821) (lf 117110136348821)) (lf 1466531) (lf 9003002018649834406084) (lf 69826438324303)) (node (node (lf 10537361557) (lf 126456051843126) (lf 10537361557) (lf 10537361557)) (lf 136902151184537) (lf 9224371956933029675162) (lf 16443547861)) (node (lf 125906229436579) (lf 5033730115) (lf 130307766132963) (lf 3416479)) (node (lf 3288703013) (lf 6241787981) (lf 136904835915945) (lf 3408193)))) (node (node (node (node (lf 145138219417609) (lf 3539287) (lf 145138219417609) (lf 145138219417609)) (lf 7449468967) (lf 14966972615) (lf 131407546245291)) (node (node (lf 118209782145171) (lf 98966247473176) (lf 118209782145171) (lf 118209782145171)) (lf 101717107957911) (lf 122609976631447) (lf 140203773452495)) (node (node (lf 14966595743) (lf 128657088397396) (lf 14966595743) (lf 14966595743)) (lf 1581213) (lf 69825364418639) (lf 1153058410180968632)) (node (lf 127005338443943) (lf 125908377182403) (lf 13208364209916567371846) (lf 3227925))) (node (node (node (lf 1543675923) (lf 3359079) (lf 1543675923) (lf 1543675923)) (lf 62126769446953) (lf 6107586627) (lf 7315742765)) (node (node (lf 119309428007063) (lf 116559507521576) (lf 119309428007063) (lf 119309428007063)) (lf 66524816023607) (lf 66526426865689) (lf 132507192107185)) (node (node (lf 2617548835) (lf 139652607492186) (lf 2617548835) (lf 2617548835)) (lf 17114341567) (lf 6913040483) (lf 69826438225983)) (node (lf 89464347826477860678582280) (lf 127008023109831) (lf 1071984270166769830) (lf 3227941))) (node (node (node (lf 29139004465171) (lf 3441009) (lf 29139004465171) (lf 29139004465171)) (lf 3691421747) (lf 12544200349672429731860) (lf 62129856929895)) (node (node (lf 14698127515) (lf 125356405981236) (lf 14698127515) (lf 14698127515)) (lf 101717107974297) (lf 12765570287405265141786) (lf 2007251)) (node (node (lf 29139809902627) (lf 131957099724906) (lf 29139809902627) (lf 29139809902627)) (lf 1441187619047669808) (lf 15772442819) (lf 141303956250817)) (node (lf 11745468587) (lf 1663051) (lf 8121032805) (lf 3424565))) (node (node (node (lf 954862087519273109) (lf 3187075) (lf 954862087519273109) (lf 954862087519273109)) (lf 1387139475112869924) (lf 9003002017000365523092) (lf 110620845065368920025317422)) (node (node (lf 1319069) (lf 139650191573046) (lf 1319069) (lf 1319069)) (lf 9150449853405433594008) (lf 1810525) (lf 2039929)) (node (lf 810742502202319010) (lf 14161584323) (lf 134706081112293) (lf 3547567)) (node (lf 11611234469) (lf 7315628109) (lf 136905372803241) (lf 3424585)))) (node (node (node (node (lf 630813) (lf 3490139) (lf 630813) (lf 630813)) (lf 12819243183) (lf 7583965263) (lf 129207851638955)) (node (node (lf 963870386017198226) (lf 117657945423896) (lf 963870386017198226) (lf 963870386017198226)) (lf 855785096552530086) (lf 972895731106496662) (lf 8855513644349823500462)) (node (node (lf 12819095703) (lf 119861129461846) (lf 12819095703) (lf 12819095703)) (lf 1564735) (lf 140202699612375) (lf 17114816747)) (node (lf 127005875298467) (lf 15302557893) (lf 13208364209366475784230) (lf 3277079))) (node (node (node (lf 1812127763) (lf 3539303) (lf 1812127763) (lf 1812127763)) (lf 97318524526761) (lf 14295916739) (lf 7315693645)) (node (node (lf 7969714099905612644488) (lf 125355600674856) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953542185) (lf 136903762043033) (lf 9445818464107210014928)) (node (node (lf 3422871587) (lf 1966192) (lf 3422871587) (lf 3422871587)) (lf 140200686117039) (lf 7181492323) (lf 1720444884026638398)) (node (lf 128105521160359) (lf 1035945575865442498) (lf 66527500755045) (lf 3227943))) (node (node (node (lf 46732801187861) (lf 3391859) (lf 46732801187861) (lf 46732801187861)) (lf 3691405331) (lf 119311307530437) (lf 69826572574823)) (node (node (lf 14698111123) (lf 136351522422836) (lf 14698111123) (lf 14698111123)) (lf 136902151184567) (lf 122610379350171) (lf 2056371)) (node (node (lf 55528357437477) (lf 139654083887216) (lf 55528357437477) (lf 55528357437477)) (lf 12953575601) (lf 57731139264549) (lf 3162371)) (node (lf 15772000427) (lf 12175328513094859710530) (lf 66528037642281) (lf 3359031))) (node (node (node (lf 47832447000599) (lf 3416479) (lf 47832447000599) (lf 47832447000599)) (lf 1387139475112755220) (lf 52232775720983) (lf 132507192090831)) (node (node (lf 1810589) (lf 1572928) (lf 1810589) (lf 1810589)) (lf 1564827) (lf 6241820749) (lf 1693419987324829752)) (node (lf 1368103) (lf 15235342531) (lf 134705812644005) (lf 3178765)) (node (lf 1450157) (lf 6375989323) (lf 1117024664621465768) (lf 3342667))))) (node (node (node (node (node (lf 141841429446674) (lf 3490133) (lf 141841429446674) (lf 141841429446674)) (lf 1433647) (lf 14027448523) (lf 61030076801067)) (node (node (lf 100615582834835) (lf 3359103) (lf 100615582834835) (lf 100615582834835)) (lf 34638307680295) (lf 12617996333166656798742) (lf 140203907735759)) (node (node (lf 4228112411) (lf 136352327729216) (lf 4228112411) (lf 4228112411)) (lf 12819259547) (lf 14832795804) (lf 136905641238745)) (node (lf 56628540203047) (lf 5704818755) (lf 8707908163813707907236) (lf 3326221))) (node (node (node (lf 647199) (lf 3342687) (lf 647199) (lf 647199)) (lf 12819226791) (lf 5839167571) (lf 9224435015574619766954)) (node (node (lf 48929945346069) (lf 128653061865496) (lf 48929945346069) (lf 48929945346069)) (lf 1515577) (lf 66526426882133) (lf 62129856946225)) (node (node (lf 35736342732825) (lf 131955757547606) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956063) (lf 140202699579551) (lf 2056411)) (node (lf 1035927981531660455) (lf 6912860231) (lf 131407277777063) (lf 3277083))) (node (node (node (lf 12013723795) (lf 3342701) (lf 12013723795) (lf 12013723795)) (lf 106114751766697) (lf 14698569923) (lf 130307900350637)) (node (node (lf 1269787) (lf 139649252048936) (lf 1269787) (lf 1269787)) (lf 66524279119897) (lf 136354006204568) (lf 9445818463007429755056)) (node (node (lf 11476983971) (lf 131956697071716) (lf 11476983971) (lf 11476983971)) (lf 17114325167) (lf 15504023779) (lf 1153061709118554302)) (node (lf 6789194545579406164104) (lf 5973352517) (lf 62129454243881) (lf 3162411))) (node (node (node (lf 117110136283283) (lf 3375481) (lf 117110136283283) (lf 117110136283283)) (lf 1499315) (lf 134705007206597) (lf 69826438324327)) (node (node (lf 2214830101) (lf 119858981978166) (lf 2214830101) (lf 2214830101)) (lf 136901614280873) (lf 120410684874907) (lf 16712114405)) (node (lf 95119098552483) (lf 17248559281) (lf 13134550210374361710628) (lf 3260675)) (node (lf 1053937981860438178) (lf 128656686538946) (lf 128108608659625) (lf 3277119)))) (node (node (node (node (lf 13020446866) (lf 3424599) (lf 13020446866) (lf 13020446866)) (lf 3154468903) (lf 13893198023) (lf 13355929156955920744490)) (node (node (lf 118209782161559) (lf 3473791) (lf 118209782161559) (lf 118209782161559)) (lf 11437233557518980268054) (lf 122610110881991) (lf 131407411994799)) (node (node (lf 10805829787) (lf 1736788) (lf 10805829787) (lf 10805829787)) (lf 1126004372394033306) (lf 52232909938719) (lf 141303956054201)) (node (lf 100616656707747) (lf 6778626117) (lf 1892455) (lf 3260687))) (node (node (node (lf 1695919) (lf 3424613) (lf 1695919) (lf 1695919)) (lf 35737416622121) (lf 6107619411) (lf 7584194667)) (node (node (lf 101715094462613) (lf 98967321215016) (lf 101715094462613) (lf 101715094462613)) (lf 66524279136309) (lf 66526426882073) (lf 13577312604388730732592)) (node (node (lf 105563922088092) (lf 125358956118106) (lf 105563922088092) (lf 105563922088092)) (lf 12953575607) (lf 1144036915530023070) (lf 25502253148)) (node (lf 89464347826477860678582308) (lf 118211393151171) (lf 1071984270166999238) (lf 3277089))) (node (node (node (lf 7748434236364146507923) (lf 3342703) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1080969475564880044) (lf 51132995624981) (lf 130307833233580)) (node (node (lf 10671595675) (lf 117659824472116) (lf 10671595675) (lf 10671595675)) (lf 66524279021593) (lf 12765570287955625001034) (lf 203416228479026)) (node (node (lf 15235113123) (lf 131956831289446) (lf 15235113123) (lf 15235113123)) (lf 9371810785588483047582) (lf 15772475619) (lf 141304358969585)) (node (lf 8560118009301034107016) (lf 12101532530699875680264) (lf 66528037642341) (lf 3309873))) (node (node (node (lf 810733705035423890) (lf 3473785) (lf 810733705035423890) (lf 810733705035423890)) (lf 1466515) (lf 8117540287063797563540) (lf 69826438324271)) (node (node (lf 1286299) (lf 128655075131446) (lf 1286299) (lf 1286299)) (lf 136901614182553) (lf 9224371956933029609626) (lf 16443547829)) (node (lf 125905692598437) (lf 5033746499) (lf 128108474425541) (lf 3449251)) (node (lf 7315267629) (lf 7315529805) (lf 136905372803301) (lf 3440961)))) (node (node (node (node (lf 1245321) (lf 3359067) (lf 1245321) (lf 1245321)) (lf 7449600047) (lf 16040714439) (lf 130307900334251)) (node (node (lf 118209782210711) (lf 100065759117336) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091751) (lf 122609976533143) (lf 140203773452463)) (node (node (lf 10671579287) (lf 131955623329876) (lf 10671579287) (lf 10671579287)) (lf 1482925) (lf 69825364418591) (lf 1153058410180837560)) (node (lf 127005875314855) (lf 14228693186) (lf 13208364209916567371814) (lf 3277077))) (node (node (node (lf 1812111379) (lf 3408231) (lf 1812111379) (lf 1812111379)) (lf 11215908654132681343016) (lf 6107586579) (lf 7584194661)) (node (node (lf 119307280490633) (lf 117659019165736) (lf 119307280490633) (lf 119307280490633)) (lf 31339772715033) (lf 8120901657) (lf 141303419363561)) (node (node (lf 3422855203) (lf 1867876) (lf 3422855203) (lf 3422855203)) (lf 106115691372719) (lf 7181475939) (lf 210015244632158)) (node (lf 89464347826477860678565896) (lf 117661570228418) (lf 1071983720075411622) (lf 3309861))) (node (node (node (lf 46732801122323) (lf 3457393) (lf 46732801122323) (lf 46732801122323)) (lf 3557187619) (lf 12544182333624451366932) (lf 69826572574827)) (node (node (lf 10671579283) (lf 126455917625396) (lf 10671579283) (lf 10671579283)) (lf 136901614297269) (lf 122610379350227) (lf 2007219)) (node (node (lf 55528088969251) (lf 136355146301546) (lf 55528088969251) (lf 55528088969251)) (lf 1441187619047669792) (lf 15772442787) (lf 141304291852480)) (node (lf 129204361732267) (lf 58829979639883) (lf 66527500738601) (lf 3473717))) (node (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (lf 1387139475112869908) (lf 9003002018649834291348) (lf 110621361578709332567638062)) (node (node (lf 14832378013) (lf 116561118134336) (lf 14832378013) (lf 14832378013)) (lf 9150449853405299277976) (lf 6241869909) (lf 206716307046488)) (node (lf 1026915284316102818) (lf 15235326147) (lf 130307766132933) (lf 3383707)) (node (lf 1417387) (lf 1695823) (lf 1117024664621465828) (lf 3457353)))) (node (node (node (node (lf 147339658756124) (lf 3178845) (lf 147339658756124) (lf 147339658756124)) (lf 16040468655) (lf 7583965261) (lf 9224444023324234498250)) (node (node (lf 963870386419859607) (lf 119856968712216) (lf 963870386419859607) (lf 963870386419859607)) (lf 855785096552530070) (lf 999917878962077846) (lf 9372026984762365821102)) (node (node (lf 14966579351) (lf 1753174) (lf 14966579351) (lf 14966579351)) (lf 35738356211759) (lf 122610245099679) (lf 17114816731)) (node (lf 127005875364007) (lf 1630279) (lf 131407277777123) (lf 3424537))) (node (node (node (lf 3422740499) (lf 3359083) (lf 3422740499) (lf 3422740499)) (lf 132503030849709) (lf 14295916691) (lf 7315693613)) (node (node (lf 7969822190145161576596) (lf 126455112319016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953542169) (lf 136903762026649) (lf 9445818464107210014896)) (node (node (lf 87650737709102135901454371) (lf 2031736) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200686117023) (lf 6913024067) (lf 141304358887647)) (node (lf 128104447402121) (lf 5436399685) (lf 7047274597) (lf 3309863))) (node (node (node (lf 10182981046451145187346) (lf 3424627) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12282405043) (lf 117112149942421) (lf 62129856897103)) (node (node (lf 981871590655615122) (lf 139650057355316) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107875993) (lf 121510733373595) (lf 1859795)) (node (node (lf 55528894308389) (lf 139654620758136) (lf 55528894308389) (lf 55528894308389)) (lf 17248559295) (lf 59930162520101) (lf 3187075)) (node (lf 11745452195) (lf 120410416439491) (lf 7584161833) (lf 3408183))) (node (node (node (lf 47832446984211) (lf 3441021) (lf 47832446984211) (lf 47832446984211)) (lf 12416622741) (lf 47834326425623) (lf 132507192090799)) (node (node (lf 1302559) (lf 125357211287616) (lf 1302559) (lf 1302559)) (lf 1466539) (lf 6241820701) (lf 1693419987324829752)) (node (lf 56627600613411) (lf 14161633475) (lf 128108474179749) (lf 3195149)) (node (lf 15906250925) (lf 7449731147) (lf 1117024664621449384) (lf 3375445))))) (node (node (node (node (node (lf 1335443) (lf 3539285) (lf 1335443) (lf 1335443)) (lf 3288719399) (lf 14027448519) (lf 13355938164705535475786)) (node (node (lf 118207768879251) (lf 3383707) (lf 118207768879251) (lf 118207768879251)) (lf 30239992635415) (lf 12617996332616565440534) (lf 140203907735727)) (node (node (lf 4228112407) (lf 139650862661696) (lf 4228112407) (lf 4228112407)) (lf 12819194011) (lf 1826911) (lf 136905641238713)) (node (lf 10846928735012546469922) (lf 6778560579) (lf 9003056068993060733092) (lf 3162383))) (node (node (node (lf 148439304618014) (lf 3514795) (lf 148439304618014) (lf 148439304618014)) (lf 16040452263) (lf 6107603027) (lf 9224444022773874507946)) (node (node (lf 84628054252196339615170568) (lf 131951596797976) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737953558581) (lf 48934106603545) (lf 13577312605488510992464)) (node (node (lf 1297054836638056472) (lf 136353804124246) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 69823216672815) (lf 1144036915530088654) (lf 25502253148)) (node (lf 1035927981531652258) (lf 6912925767) (lf 128108608413863) (lf 3178785))) (node (node (node (lf 14161207443) (lf 3162479) (lf 14161207443) (lf 14161207443)) (lf 132503030833321) (lf 14698569875) (lf 132507057823917)) (node (node (lf 50029859659795) (lf 100067638165556) (lf 50029859659795) (lf 50029859659795)) (lf 35737953443865) (lf 1794139) (lf 811091)) (node (node (lf 12013854883) (lf 136354743648356) (lf 12013854883) (lf 12013854883)) (lf 17114325151) (lf 15772459235) (lf 1153061709118423230)) (node (lf 8560081976655523119240) (lf 5436383241) (lf 8121032807) (lf 3244331))) (node (node (node (lf 117108525703317) (lf 3408249) (lf 117108525703317) (lf 117108525703317)) (lf 12282388643) (lf 121510330671253) (lf 61030076833871)) (node (node (lf 6241394717) (lf 1490998) (lf 6241394717) (lf 6241394717)) (lf 136901614280857) (lf 9224371956933029675210) (lf 16712114389)) (node (lf 125905424130211) (lf 9445602264933327044768) (lf 13134568224772871192612) (lf 3326211)) (node (lf 1417261) (lf 128657491869899) (lf 136905372803303) (lf 3350935)))) (node (node (node (node (lf 1122313) (lf 3473751) (lf 1122313) (lf 1122313)) (lf 4228243499) (lf 14966972619) (lf 13355938164155175485482)) (node (node (lf 100615985488019) (lf 3539327) (lf 100615985488019) (lf 100615985488019)) (lf 11437260579666835849238) (lf 122610110881943) (lf 140203773485263)) (node (node (lf 10805829783) (lf 125358553464916) (lf 10805829783) (lf 10805829783)) (lf 1581237) (lf 69825364451407) (lf 136904835801273)) (node (lf 127004935774371) (lf 6778691653) (lf 57731273482279) (lf 3293455))) (node (node (node (lf 13825851550) (lf 3457381) (lf 13825851550) (lf 13825851550)) (lf 62126769446959) (lf 5839151171) (lf 7315742821)) (node (node (lf 119307280507029) (lf 100066832859176) (lf 119307280507029) (lf 119307280507029)) (lf 35737953558569) (lf 8120901717) (lf 132507192107241)) (node (node (lf 105563922071704) (lf 126458467762266) (lf 105563922071704) (lf 105563922071704)) (lf 12953575599) (lf 1144036915261587614) (lf 25502253148)) (node (lf 89464347790445215167578120) (lf 127007486173379) (lf 1071984270166999206) (lf 3391779))) (node (node (node (lf 1220629) (lf 3375473) (lf 1220629) (lf 1220629)) (lf 1080969475564863656) (lf 46734814781461) (lf 131957302001836)) (node (node (lf 120407194837147) (lf 119858847760436) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719541) (lf 12765570287955625000986) (lf 2056437)) (node (node (lf 8338730055520019054755) (lf 136354877866086) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1581121) (lf 15504007363) (lf 141304358969537)) (node (lf 1400875) (lf 12101532535097922191368) (lf 7584161893) (lf 3375413))) (node (node (node (lf 954848893111279762) (lf 3506553) (lf 954848893111279762) (lf 954848893111279762)) (lf 1482805) (lf 9003002018649834406036) (lf 69826438291535)) (node (node (lf 14832345243) (lf 131953610063926) (lf 14832345243) (lf 14832345243)) (lf 7084382990303170461848) (lf 9224362949183415074970) (lf 16443416757)) (node (lf 125906229469349) (lf 13356277955) (lf 130307497681093) (lf 3482023)) (node (lf 7315234853) (lf 6241755205) (lf 132506789388457) (lf 3522881)))) (node (node (node (node (lf 1376393) (lf 3391835) (lf 1376393) (lf 1376393)) (lf 11879702699) (lf 16040845519) (lf 131407411962027)) (node (node (lf 819742003801809042) (lf 105563317338136) (lf 819742003801809042) (lf 819742003801809042)) (lf 101717107859607) (lf 999917878962176198) (lf 9372026984762366017742)) (node (node (lf 12819095707) (lf 136353669906516) (lf 12819095707) (lf 12819095707)) (lf 1482909) (lf 12913148743045081579550) (lf 1121530463204868280)) (node (lf 100617059360931) (lf 15302435010) (lf 13208337187768711561254) (lf 3211543))) (node (node (node (lf 3422724115) (lf 3424615) (lf 3422724115) (lf 3422724115)) (lf 11216124826914795126824) (lf 14430150867) (lf 7584194637)) (node (node (lf 119309428007061) (lf 119858042454056) (lf 119309428007061) (lf 119309428007061)) (lf 66524279136297) (lf 136903762043093) (lf 141303419347177)) (node (node (lf 6644080675) (lf 1884262) (lf 6644080675) (lf 6644080675)) (lf 106115691372703) (lf 6778806339) (lf 210015244632126)) (node (lf 101716168335525) (lf 126457663250626) (lf 1908841) (lf 3162407))) (node (node (node (lf 29139004497941) (lf 3482023) (lf 29139004497941) (lf 29139004497941)) (lf 3557187603) (lf 12544200348022960848916) (lf 62129856929871)) (node (node (lf 120407194820755) (lf 128654940913716) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719529) (lf 122610379350219) (lf 2056419)) (node (node (lf 55528894275619) (lf 139653681234026) (lf 55528894275619) (lf 55528894275619)) (lf 1441187619047604256) (lf 8634112179769926238370) (lf 141304291786944)) (node (lf 11611234467) (lf 58829979607107) (lf 7047258153) (lf 3506485))) (node (node (node (lf 30238650343447) (lf 3375485) (lf 30238650343447) (lf 30238650343447)) (lf 11363446580124630417428) (lf 1761367) (lf 132507192090855)) (node (node (lf 1286293) (lf 117660629778496) (lf 1286293) (lf 1286293)) (lf 1564851) (lf 6241869901) (lf 206716307046456)) (node (lf 1026919682631049378) (lf 13624729795) (lf 130307766132901) (lf 3178761)) (node (lf 15906218155) (lf 6376005711) (lf 1080992019110461608) (lf 3162443)))) (node (node (node (node (lf 1417373) (lf 3195229) (lf 1417373) (lf 1417373)) (lf 11745452199) (lf 1712334) (lf 9224444023324234498218)) (node (node (lf 963870386419851410) (lf 1245208) (lf 963870386419851410) (lf 963870386419851410)) (lf 828762948696850582) (lf 999917328870719638) (lf 9372026984762097385646)) (node (node (lf 14966841503) (lf 125358687682646) (lf 14966841503) (lf 14966841503)) (lf 35738356211743) (lf 140202699612367) (lf 2089211)) (node (lf 819750800968704162) (lf 5839052867) (lf 128108608643271) (lf 3522841))) (node (node (node (lf 10134659219) (lf 3391851) (lf 10134659219) (lf 10134659219)) (lf 106114751783081) (lf 14698602707) (lf 110016382146554406048989228)) (node (node (lf 7969822186296669536392) (lf 128654135607336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023605) (lf 136354006221012) (lf 8892402629997261095088)) (node (node (lf 11208532131) (lf 2080894) (lf 11208532131) (lf 11208532131)) (lf 12819292335) (lf 6913024035) (lf 141304358887615)) (node (lf 101716705222821) (lf 5973270597) (lf 57731273498665) (lf 3408169))) (node (node (node (lf 10182981059645553156114) (lf 3473779) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1482931) (lf 121510599237829) (lf 62129856897071)) (node (node (lf 1286173) (lf 105565330604086) (lf 1286173) (lf 1286173)) (lf 136901614297257) (lf 122610245066955) (lf 1859763)) (node (lf 55528894341157) (lf 141300197744825) (lf 55531981545509) (lf 3195139)) (node (lf 129204361715875) (lf 129207314800843) (lf 8121032745) (lf 3424567))) (node (node (node (lf 47832447049751) (lf 3473789) (lf 47832447049751) (lf 47832447049751)) (lf 16443187381) (lf 12617996333166656897094) (lf 140203907735783)) (node (node (lf 2214846487) (lf 126456722931776) (lf 2214846487) (lf 2214846487)) (lf 1466523) (lf 12839352759550854397980) (lf 141303956283625)) (node (lf 56628003282983) (lf 15235375299) (lf 134706081079493) (lf 3244301)) (node (lf 1417381) (lf 6375989319) (lf 1925227) (lf 3391829))))) (node (node (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (lf 4228259887) (lf 14966989007) (lf 13355938164705535475754)) (node (node (lf 100615985504407) (lf 3408255) (lf 100615985504407) (lf 100615985504407)) (lf 11437260579666835947558) (lf 122610110882003) (lf 140203773485287)) (node (node (lf 6375596055) (lf 117661971955796) (lf 6375596055) (lf 6375596055)) (lf 16845889707) (lf 52232909938767) (lf 141303956185305)) (node (lf 10847144907794660253730) (lf 55531042021443) (lf 9003074083391570215076) (lf 3211535))) (node (node (node (lf 1433759) (lf 3375461) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 5704933443) (lf 1941613)) (node (node (lf 84628054252200188107210760) (lf 136349643374616) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 31339772813353) (lf 8120901719) (lf 13577312605488510992432)) (node (node (lf 106113677893785) (lf 139652339056726) (lf 106113677893785) (lf 106113677893785)) (lf 69823216672799) (lf 1004422578034032798) (lf 3113068)) (node (lf 1384489) (lf 56630687883331) (lf 131407143526567) (lf 3211553))) (node (node (node (lf 12013756563) (lf 3285391) (lf 12013756563) (lf 12013756563)) (lf 132504104607913) (lf 8043744303020015894674) (lf 131957302051044)) (node (node (lf 1270031589472165906) (lf 105565196386356) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 66524816023593) (lf 52233044189259) (lf 811059)) (node (node (lf 15235080355) (lf 139653278580836) (lf 15235080355) (lf 15235080355)) (lf 140200551833775) (lf 15369789635) (lf 1153061708313116862)) (node (lf 8560118005452542083208) (lf 5973352457) (lf 66527500754985) (lf 3178801))) (node (node (node (lf 117110136316053) (lf 3424633) (lf 117110136316053) (lf 117110136316053)) (lf 12282388627) (lf 134705007206549) (lf 61030076833839)) (node (node (lf 6241361941) (lf 125356540198966) (lf 6241361941) (lf 6241361941)) (lf 136902151184553) (lf 8191345281055680184474) (lf 16712114357)) (node (lf 125905692565667) (lf 1597507) (lf 13134568226422339960868) (lf 3350935)) (node (lf 3020251173) (lf 5436448837) (lf 132506789404841) (lf 3375425)))) (node (node (node (node (lf 2751668233) (lf 3490135) (lf 2751668233) (lf 2751668233)) (lf 4228243495) (lf 16040714443) (lf 131407546245323)) (node (node (lf 118208171532435) (lf 92369177608216) (lf 118208171532435) (lf 118208171532435)) (lf 11437260579116744491030) (lf 122609976631495) (lf 140203773485231)) (node (node (lf 12819112095) (lf 126458065109076) (lf 12819112095) (lf 12819112095)) (lf 1581229) (lf 69825364451359) (lf 1153058410180968664)) (node (lf 100617059377319) (lf 55531042086981) (lf 61029808365607) (lf 3326223))) (node (node (node (lf 1204243) (lf 3506533) (lf 1204243) (lf 1204243)) (lf 62126769446957) (lf 5839151123) (lf 7315742797)) (node (node (lf 119307280507017) (lf 105564391079976) (lf 119307280507017) (lf 119307280507017)) (lf 35737953558553) (lf 5973385241) (lf 141303419363565)) (node (node (lf 1335331) (lf 131956025983066) (lf 1335331) (lf 1335331)) (lf 12953575583) (lf 1859683) (lf 2089087)) (node (lf 89464347826474012186542088) (lf 127008023044291) (lf 1044962122311188646) (lf 3178789))) (node (node (node (lf 29138736029715) (lf 3408241) (lf 29138736029715) (lf 29138736029715)) (lf 1466419) (lf 12544200349672429731908) (lf 1957999)) (node (node (lf 10537361555) (lf 1474612) (lf 10537361555) (lf 10537361555)) (lf 101717107974313) (lf 12765561280206010400794) (lf 2007267)) (node (node (lf 1351717) (lf 139653412798566) (lf 1351717) (lf 1351717)) (lf 35738356162593) (lf 15504007331) (lf 141304358904001)) (node (lf 1342097980676988962) (lf 12101532535098593280008) (lf 62129454227497) (lf 3391797))) (node (node (node (lf 954862087519248530) (lf 3539321) (lf 954862087519248530) (lf 954862087519248530)) (lf 29140480991253) (lf 9002984002601856041108) (lf 69826438291503)) (node (node (lf 10805813397) (lf 136351656640566) (lf 10805813397) (lf 10805813397)) (lf 9150449853405433594024) (lf 9224371956382669815962) (lf 1117027413064843444)) (node (lf 125906229502117) (lf 13624713411) (lf 125909316706469) (lf 3514795)) (node (lf 11879686315) (lf 7315497029) (lf 136904835899561) (lf 3547567)))) (node (node (node (node (lf 368669) (lf 3440987) (lf 368669) (lf 368669)) (lf 11879702695) (lf 8781650092566125297862) (lf 131407411765419)) (node (node (lf 963857191877664914) (lf 116558433779736) (lf 963857191877664914) (lf 963857191877664914)) (lf 105015642742935) (lf 999917878962176150) (lf 9372026984762366017710)) (node (node (lf 14966579355) (lf 139652204838996) (lf 14966579355) (lf 14966579355)) (lf 105565197271196) (lf 122610245099727) (lf 1153058409375531192)) (node (lf 127005338427555) (lf 125358554259650) (lf 13208364209916567142438) (lf 3227927))) (node (node (node (lf 5570207763) (lf 3457383) (lf 5570207763) (lf 5570207763)) (lf 11216124835161333678124) (lf 14698586323) (lf 7584194605)) (node (node (lf 6789122479188201341064) (lf 1376296) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136281) (lf 119311441764505) (lf 141303419314353)) (node (node (lf 2886000675) (lf 1917034) (lf 2886000675) (lf 2886000675)) (lf 140200686117047) (lf 6778806307) (lf 210015244501054)) (node (lf 101716705222823) (lf 126458200178887) (lf 62129454243941) (lf 3211559))) (node (node (node (lf 46732801155093) (lf 3359091) (lf 46732801155093) (lf 46732801155093)) (lf 3691405347) (lf 12544200349672429617172) (lf 62129856929839)) (node (node (lf 14698143899) (lf 131953475846196) (lf 14698143899) (lf 14698143899)) (lf 106115288719513) (lf 138003676373211) (lf 2056403)) (node (node (lf 29140078370853) (lf 136355548954736) (lf 29140078370853) (lf 29140078370853)) (lf 1441187618644951072) (lf 1876069) (lf 141303889133760)) (node (lf 129204227498147) (lf 12175256455500821782594) (lf 8121098345) (lf 3522869))) (node (node (node (lf 47830836387863) (lf 3391869) (lf 47830836387863) (lf 47830836387863)) (lf 1387137825643986964) (lf 52232775721031) (lf 140203907735787)) (node (node (lf 14832345237) (lf 119859653066816) (lf 14832345237) (lf 14832345237)) (lf 1564843) (lf 6241869853) (lf 206716306915384)) (node (lf 1026919682631073957) (lf 14161600707) (lf 134705812644037) (lf 3293449)) (node (lf 11879686309) (lf 7449747535) (lf 1117020816129425576) (lf 3195211)))) (node (node (node (node (lf 1409180) (lf 3277149) (lf 1409180) (lf 1409180)) (lf 12819226795) (lf 16107839694) (lf 8781713157805590528170)) (node (node (lf 1253401) (lf 125354526933016) (lf 1253401) (lf 1253401)) (lf 855785096552431766) (lf 1777753) (lf 9372022478413690945710)) (node (node (lf 8191210140627843104918) (lf 126458199326806) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823350956087) (lf 140202699612319) (lf 16846250203)) (node (lf 1035923583082487970) (lf 6912794691) (lf 128108608643239) (lf 3162395))) (node (node (node (lf 10403094675) (lf 3457387) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 14430134467) (lf 132507057873125)) (node (node (lf 7969822190145161576584) (lf 131952670539816) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339638497305) (lf 119311374647448) (lf 9445818464107209818288)) (node (node (lf 11476967587) (lf 126459138850916) (lf 11476967587) (lf 11476967587)) (lf 12819292319) (lf 7181459523) (lf 141304358756543)) (node (lf 101716705222793) (lf 5973352519) (lf 66528037642343) (lf 3424553))) (node (node (node (lf 117108257235091) (lf 3506547) (lf 117108257235091) (lf 117108257235091)) (lf 12148170915) (lf 134705007239381) (lf 69826572574799)) (node (node (lf 1946378261) (lf 116560447045686) (lf 1946378261) (lf 1946378261)) (lf 136901614297241) (lf 122610245066907) (lf 1728691)) (node (lf 10773132750418941878306) (lf 12953526449) (lf 13134568226422340206660) (lf 3219847)) (node (lf 15772016811) (lf 129207314768067) (lf 132506789404901) (lf 3506487))) (node (node (node (lf 10256632915856673923090) (lf 3506557) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 9002839869819446395028) (lf 12617996333166656897046) (lf 132507192058063)) (node (node (lf 4228128799) (lf 128655746220096) (lf 4228128799) (lf 4228128799)) (lf 1400987) (lf 121510733455517) (lf 141303956283609)) (node (lf 56628540153895) (lf 8338874188302428700867) (lf 9003074085041039229124) (lf 3260685)) (node (lf 15906218149) (lf 7449731143) (lf 61030211084331) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x289c42c47dd90d21f725a0c889167f21a441a4b3d83c2188a59dc15b04e2285c4f74b398962015c43686f8966f152c30d47df901e20943ef4b35800a001c2aa4b3386621d0a598c80910f221623fdc423074a0e3423e87fb089d2cbe2a186e0965b21d43944a8b95162c32595c15b04f12ca611881b0964f201c4314b2580f211fa58bcb1704e52c8e1be83e0964309743704b1f84621a9a58ec38d089d2c6e211844e9633193c2c84b17900e1f3258ac6530e652c4e17e86e096230b7414e4aaf8ba22abc4f74b0f85c61c42586c42308a12c2e4e1856093031b2c4c086f8961306642d94b0787c613ba3f6c5550dc11dc63b887ec960b0f8c2764b038cc61642580c71d0e852bfe56e8983930620aa57ec5b90de52bee331859295f306a41a84af78716157a57ac42d0eb52bce14389fd0fb92bc629986290b96157a3aec8730eb926864d0802495df0e6c2404aed83d20d5a575c25105112ba602a82729487015c5214ae790621dcc43186f295cb0d043a147798ef2006a571c5d115c30e342af4adf85861bda56ec62d0e4d266e43287698ed221dc393475b8eb6266a56dc3a508f92b66432872b8ed221dc3954985930a1ffa436c86d0ede1142556c72b155a21da56bc05704e52b561c68ad38abe2b464c2882a959f175c3794a418e3e10f452047f590e21fd21cbc36f072d2b3621b84e89597010c04a4ac985aa2b1e0c981c8958b1a040cb85ac95870b5414c4aa587622a92560c009075e2afe2d585af0d02067255bcab70bb6173445c4abd8d021b0255bcab712852aee2a185849573249c25a8916956f175445f4ab58b76175445d483b87560dfa264c72b10ea1dcc41d88570c0a13243654ab386721a143a34ab18cfa16aa514c4b714512abe4e186f2955b1da4555c8650de52aa60c5829c954f222443386f28fe721543f94aa58cfe16aa551c6270afd2a860cc829c953f1ff44324a9d89e21ca254dc31f0e6906b60bc81ac95331b9c1728710952f152c2d5476b90561dac43d898e952b1c94549ca1110e92a4633b89c8951f0c7c39b4a8d93fe11f2405c86910152a2e3fd847c900f221440341b3846206ca544c9f5104d2a1e2f88754950b14e42df8a83874a164252cc3f514b1208e38d87448f1f208c3b3c0250ece1e3a540c0d909dd29fe1b683b494fb21ec3944a7b85a61c5253cc0d9061529de33687328f7f21a43df4a759422209a539ca6f0e5129c643686f694df260c3e84a6d93061ffa535c3a514d314c42ca4a678656291a532c1930b59298e41487bc94c3148452fc6910e812976111802c94b717943874a5987ee1cca52bc31114ab0c3c00f4a538dce0b8438947cf90f21f3a414c879105127f64fe873494a3198c2cc47d98fb222143f348678ed6219a3cfc8710f3d293e44187730fce0d4a526c73708021cd23d0c8730f41292e23e83ff0e65292632f8732948f098c14d4a4590d620dc2c94a438846114a3e9c25b05a60a6a3e0c7d3035e1db63b687c09483145c51fc3dd09dd28f62f482e70e2128ee33e874294731bdc51bc729146b2194519c87910ed28c63b488770e5128be37284b50e2928b637284b50e1d28ae1708710945310d424c4a278ed220ca512c505092d280e50181ae9447146c24e4a218c9e16b250fc8830ee6218c37b4a0985ba2822401c3df09dd1f5e3b887d68edf1dbc4014a1d8736126250dc453105b20b442a88008fab200c41287d48ffb21e43fe4a198dce0b8c38a4a17935e1f4a50ac7351427218c508c8851105283e4fa8862941b146424e4a0b87461642504c26305391ee643087b8940f0b643884a0394061f023c3c2d90e251d7e01287870ebe1e840634a058bc21c3a501c76d10d61bea500c3a908fa10042c849ff901627f6434888893f70b843a8871093f310ac28383a908f927064e087ce93ef096c169829c93eb221441849f388da27c607c801e93df0e342b149ed8a6215824f5c0f90a0127a621286ca93cf10d425a84968143094444188890ee61dac3e687e70fba09cc1a980a1051127962c089e38c8a007a4f0c3930b09277e20989ca93bb1a4c209802c93b7078431249d9831a17a42d749d78cea18924eac6e70dc1274e299862d0c092746299862d0e4e18144e7c875139b221441d49cb844e00b24e4c74b0e81271e3288934938b152437049c39052270643c8864937f01f403d89b8937b22744ddc057119d20de42a8836937306040c189899312000a4dbc271029e161a4dac2f70e9126ce1a285230e9126c606c84e8935f1db441649ad80f20a224d5c17f050d1fee3fd88069353127c24a895e934f152c37047fb8ee61fea4d2c61d1347080400f49a18f0e267e00d877b8ebe1dea4cec6510b25266e3ac8002933315441ef8622932f000c00d875910e21de24cac28710c6264e44287d893230f7428e84e4931f18cc393498d87b60dfa4c5c30509d12626012875d10e61e1a4c3c7870049261639289838ed621ea4c0c857110a218a4bfc37306de186a4bec18d0b5d25ee045849892f316fc37a4977832616ba4bac2630dc125ce2e586f492e3019c237496f85621bda4b6c5bf0de525ae15e88dc92d3237416388ac92cf129c48d496592c6237415e88c492c70aac15888c692c325844a2894d0b6e255a4b0c961127e16fc4a149618b72172c4a5495f9276257648584a31235) (ReplayFast.packedGroup 6 0x18b42af4c618a66157a626cc4d12a218b44a145258a4a1054295802702361a742d0849898bf009c2964c5d8aa614a612f86e08a4b14a4014852498b710e42a886e098b3046c04b4c57927612cc44e4c4b989624ea62ac11b0139314e2a685aa938f271c49b4c518b9e17644a24c4f989e22b4157888e989f0b141568892989b18ac31989409137226c03c88e29897246c255889c988700240a48bad87c218925bac5510aa6002a560ca170a0211a250bc46f01ee11a2442c26110f310ec370487381220a6a438c36f18692176376800504c2217223dc47b051521a62c38859827e2162430c5d90de9217e26a84ff03ea007a42ec06302e709fc0fe817290b70f7c1bf41f58c3607d4312485983e205c23ecc7d906a1215e0ac89ec908f16f450b48418a9a2b02412c43f175920863918b748ff712843fd47e5842a310a00dc7e50035000e3f28002804b2084012477790421dda3bfc8470efd1d9642387648ec7211c3b1476190c21d823d8c8610f611e5e43087968f2321843c8481d90e6210240cc87310391fde43987f68f8721c43e147b590e21ed23c6c8690f19205643c8858827721e409d481390f220523c5c8850f151fbe44288128f3b1fbc3ce480f904a20623d6c825101d1b2e42f86ca8f1b216c365478b90ae1b2a3c1c85d0d9504ee3d6813a804b1e34012477f8f16009200dc78300351df63be801a8ecb1dfc00d40038eca000a3b1c76300051d863b0800293b7154c39089da93d314cc4f440a1855202824d2c72113492fd62538bf49677175459d4bbd8c662ef2544c53115112ea62e08ba896730b0c59c4b75888a2dd25f2c53117c92dce38f8b72950b19445424a518a7229425fcc26517f12f663718bd897c70b5c5f14b498b7a2d225f0c6e717c12ace3a78ab2958b153c56249d78a96275a4c8c71f132127662a789d898931c644d34c1583e23052548c71915212f5e3728bd697231bac5c849b38e3a26ca4ccc71f1331311e2f78c0a988b1b4424a4aef851a0a240bc86c915de16c23acc5310a7614f400181610eb221c43d74c4383de092a620c26317f930fe07c8502987b0ec42d94c3b91061cd261cc3dd0c35102635d84090d8530de1ee854b0d12186a61ac6250c36076432648558cfa2c0241fc855107d30ce4cd86f6986305e41cd85ae985f05ac0e54c2d84e21f4643487d0907b21e441e4c2b83a208a2614c641003d1e163c2802496a70e945a94c27842608441434c2590ee21923c0c01b10421e02611c509184310ac23e4c1f8d8a157a60ec62b0e4d306e128807905520a2c3ef84828f932c545498b768ef701cc145475d8eba000a119c23300361dec3e44c19809a09ca60bc03f01d201ba60ac13f02e9304e4cd86f298231da4443487790f221dc4c74589830214f42c945838b061b3c2c44c0f8cc61cca606c14f04e1302e3718714981314643a44c0789e22dda602cc050b212d9e37185ef0e2120c65b38830921310ac4844c058d8a1202601c6a718031c9c519884e934b0c2c07589a497ff1c7c30e4bfd83260a6241ac869106a164a5fdc5cf163d2fe60cc82a097ef046408e89e697eb17141d286f3164e120a5f9c5130e6d2fc603c84a9090127f64fe883497df0ecc20284130d792fb619f89de97d708840f14be9938209c25cfc361173d2f9e3a5870e97cb16e437a8a0f0b2901b613f80f500d92f8e19a808705352f862f88b0e90b321643654bdf82ca16025eec68517b70d0c3a14bd98bd616225ebc435096a11b24f4c38d13d2157c4d7885c942f056c50b8b4897ab046424e437b89d213ac1bd83e294c714c42998948835f298c0d7478590e21e1250bca1704e12f4e1b783e295131644544855e96631b2c598847c97a31d243a083310ead2e5e2e8838d172d211643888448f33009403f878b108e1e625e7c4ef06061b825e6c25113592f2e31687249793189c39246ab84621aaa5e3c5b70abd2f163198bc48fff21a43ff4bc5871a2f0e4c2844e97831a945dfc72b109d2ef62e6872513061582415c86910551e6e434879a97771d343894bb985fa13ba5dbc31f17612ed63a88a5a97670bb438a4a538ea2294a5d8c2510e520a945d747f190d21fc25d7c87b0fba0a223f0c7ef0fc1186630c830a975b001c1d7809509392eae12d86eb0dc12ea6298863315c12e9e23e8591174b20dc4064a1394261cca5d1cb410e652e8651a86f4973f0d6c14c4b9d8a8a2e6e39086e0973317842d6485390aa214a5cbc6f3172b2a7c2274b93886a12525c8c54302da178c2c24b8d8c522e325c7c659074a2a365468732888f00140048446971b14cc2b04b8b8bc615fa3c4c78900492e261d28480970f28dc3794b8581be031a5c1c3410e892e06198874496ff16d43794b7d946e2dee2eb86f496f318cc3964b778c561c925bac00701b22c1a4e7c9cf0c0d2dce36f83df13320c242774b7194e609c25b7c2fb0c452db65a0859696d727d443a4b6991021f5c138488391062d9e442884c96cb019c0604b638ee61cda5b0c72516bf2a4c3994b5d89e228da5adcad90de92d6651b86f48ee7220c3b98b2c96af0b7c05f4b558ca22d4e29c859096a309441394b1987362c625a5c04d16952d3e1288270969b022c5144b4b870211ba5a4c15b13d9185630a830a968f152c4ba4b4580ae09d25a1c17f0b25289e0bf86cb0b26)) (q (ReplayFast.packedGroup 6 0x383e06b8a9d09d138364328a331bb9382e334878497d30aac1288be90de90c9e1938289020e1cda1f6c3ed0e49106e20d89a09c131bdc703cb270901381621b847087af0da41eb4e038fc20a2a700c71d0e9137fe1da849c8f07173c3c14dfd8f16218a522c17f056a291443043bf8d4a1bcc1df859097031d3438e8b80944f194429c8a269bf70c646fcc5050e9137de3b8835087cf0f9c1f48b1a9beb08bc1a84df383be18726f8c31f050d37be15e8a389617174c0ad8b0b0de937b629a85370eb537ae1dd85908fab0e344f782750d8a1f526f4c2eb0e25379e5658029076937961188de38cb2300a6f0c2730fa237126efc9af19bd377631387269bb70e945aa4b178846129402b8b17164937660ad85cf046236ac3f583509baf030405e810d025537561d985b29ba70cc43a68744870f0e3c1c389969ba31e2c43a410b8db21b7c095810b1b9a13a26e7c40d09d93736088812a9b97190c00f4dc982fe14ec145807b0ec11e7600e864a869f05fc03c83a50b92003c5f8880d10221db43ce87e10362029c1a7828c87530e9c1d489889b8f03442764dc590f61c9a6e1c4f10e59370603c88a89b7f20cc2c94dbd861607cc18b4dbb83e60c2a6dcc251108d36de1058137039d36d6375816d0b0136ce11885d90d5136c615c815b1b552ebe18f8251175e1c9a5c6cbfb1052213a3c1c5330f062e326d7c12306ad36b61448d8d063a1e126d5c82b0fa215846d4c6c704e1369e3c1855e9b4b1b443668da393e213a266ac54b19a9368631d87269b3f14dc1298814980318cc29885b70cb230042c88769106536761698298980336743198c009b23267c6c84d9d8cb216dc29886330d4a0eec68f855e9b3720c43534d998a421a443a44d978e9a334a6cac1130129364e2a6854f001536461fe8d8f8212261a6c6c289041e0a2a1cec42d073a12026c5c19305ba071a6c4c04f04aa09ca6c3c2bb0fa220ac13c827100aa013c36382530ac2158c31c863b070a265a6c2c955129e267629c899c9b07174c37a4d818a1a29da6bfc6750b5935f62ee86f49af712642088a7e9af314343994d7786da0e4a6bac425099935ce258805715be27064e08272951b0e845464d718b9622e26b7c13502c135b602987609ad714ec3c64d698dca1b8c48646cb8ede1b2a56bc2bb15ad359e1b683948f1f173c5c645158f1e14526b2c37508160eca5c6c15b17191f563ea84529ac71ccc58a865912912bc65788a7594ea2c523c1c9af0f0535861c483c89abf14e440a4d5d8bca1c526adc6370e4d35660f687269aaf18c4393417b8a7a05ec2c94d5586de0e526a9cd2d08e1354629f87609a930e746a44d4f8fa209ca6a6ca6f04e5352e21a843719093526216847c9a8f28cc5124d45896a350e2f08c0a9a83108c23e4b57811612e45ab4d2f9a5e139269fc63f0afd34f642c86229a77111413386e09a7310442954d378ca624e269ac2651a67154c3704d319a5a13b2697c11709d9029603980a4952f248454b891e9a5b03a401f806a9a570fc44cf4d2982a209d2693c63b10ad349620e86b89a472a4c39b4c998dca3262690c5310b7a158a40fc4fd0eca207a514c4b71451347e4c187269453022c14d8a290da60994133846906da002a68ec4b50976226268dc915128a10dc374846c9a3305444cb4d17872211a268ac43d09723312689c8370f0534462988b3a949714445254d0f87fe11f2199c33319a534362a585b29a17235c32c88d29a13235432988d69a0f150c2a28d05926a340e33189369a0324e4329893699ff0e042c24cfd8dc6150c65183af13c128963ed888705121cdc0398a2486670ba425c86d30da22f8c04584970536145c199802c99f7108c4934cf98f16209c2b04cf784ca099c0054cf5876200b2679c38d08a5309e104821103551e5e1448c270f2e0202678c38d0acd33be32c88fc99db250c329894099a70ba46694ceb8bd61c420ebc55303ae2ffa674c42308fd339e02c827299c3150c31f8ce099cb1514321858699c7150c670c5df0b01337e0ad856699bb10345e94cdb83fa05c2436c86d0ded336629d8cd78a7a262266ac6750b55334e25c871299a317842f5844d926a196449c442984ea1b142268562884f109c214875a999f23ec2f088fc999b141403989e6999710cc3b04cc988222f8c2954cc7886a12dc662c08b092d330e2188814998305f40bd8988997f12dc2344cbd94261bd265dc5850afe07fc0b84cb984620d4265bc08b053532d60bf8afa9967103c1f04cb18fea1de2657c381029e2aea656c009027a2782655c4a1121532a64ff8732994f221c3994ca588260eca651c5430bc216aa650c43907220dfa64fc5430afd3276202841c993717943884c998976325e16f871280ff1d743ca807e99271b9425d8c92992b0eec2274c9385d21c4a648c2df0e211e5e3cb8788991f20544434c8d871e113a645c42b08fd322664482c7057a22aa644c8af0582231a643cc87056a0b044624c8791560aac4564c85927a24a4284891a83a7074c3104c8388de0db424c4c818a4231fe291802c98fb07844d24c7b946a2b7263cc079090531de475862d11cd31d6088812898e70884112814c98e3065c2d94c6f83c230a430e4c6d9852186a635c11b01352bee29c8afa98cf319c634c9550c5a251a633c95518c2251a632ca6318c7) (ReplayFast.packedGroup 6 0xd1c0164ee1844a00b264ac6c519292b562dd8ad4944f170c513434f89520d3a67ec2af1dc12c5e1288b1698cb178467e4c438db2310a5e6c5fd18c927b61548bcc90e716dc4f6469784ce21ca34ac69500561a5a56ac53115a9376615c8dd89eb718cc6014a458b8e29121a7c2ad069d2a162e28a84955f12b45574d73859235ca5d7c2a5175d2c2e1608b0a962f0aa458b487186e621c2621c6dd1885320e21c8c829d5314cc7544e35857238d2514c43514512c0e29c8b0290bf135c42f49fb8dce27ea693c5bd1a4d376e2e08dda95c314cc5704e978d023a5a729c71f1ca538763908e1c98e3153c63848858dda22125eec71d17b92cf62a98b3c986f1c7c61b4d0d8d0e3432502c6e3140932862a38ca09e0f102c783456d8ada3afa6cac0411b29286e0208a1a969f0a945a74f5984d21b827abc4350dc1013e02782749833094460c4f5584d61b827a9c3b30b5d3d4638680b89e57098c7954f4f800a01aa3e0c00f0f822d127a6c14f0b093d262f786e91e91384e18f8e129383270437b4f4b80ce13027a4c4bb05d61c527a3c71d0dc13d1618f8e869e87098c5ce4f41828a0672701ce0310713cfe3a68c929e7b078430e4a0d887a283279dcdb11b89307e3fe8829183d3ce60c582989e6f270437a4f35863a0d4a799c6331b7108d61a98357040e08d2798c6770e321d3c5994c1f983e113a797c25105153cb619b8ac29e570d0414c4f29902a2022793c66f0e6a083c7894f25800e01aa791c78719a602523b9c7730e693c8600383949e3f1c2c14d4f1d8dca12ec6ae4f1b83d60d5a78cc7530d7d3c5e048804a9e2b0c8c39b4f138a62164a788c1770299367612d8d9c9e1f10f44ba4d83858e360a4fec31f0a6216f40bf89fd0b253c360ad8be89e17304439a4f098ca630ec5fd483582fe20d2783c37507693c1622086e09e071d543874f018856142456d4871872221c2602c3a518093bfe39b8efd820a11fa77dc2a318651cae39588089df313ec3944ef789f20e242274ef59c362a3a779c637045e1a9a523c341148d3bc619b87449ddf21ec71c4eed8bc21c42775c34b02860c2a774c4430dc1343e31b8c3280ef01dc289847e880310046874a4b900e28445254ee7888a036439184e89dcb0c8433787348367176c00782c503652a8e44488870ffe28cc227872507022a8a771c72914db29b471b43f587ea10043524ee1863e26b276fc3df09c925de2f189769dbb08c41ab4edb8f4a049276cc37907693b5e1bc83b883730a840dc829a95cf1bcc4e18562950b129c5738a849dab28dc57e4ed38c5a1582768c6f710ca3b3e5198e389d9b02d40384ecb8ee61cca764c63315a52f0e3158bc29d8f13cc3924ae18b9a2b82762c0d909d93b0e75f84689d8311c475fc37307293af640a87db13593aee04e80b89d730e6c66a4d2984a634a275bca1114913ad627682ff0c453ace06080bf007a02726eecddd0d793ac60828bf49d5f108c56d4ead8dda019c23646bb848e1aea755c5f105ba1c42737c7191cdd3aa6314860488f71b2423d4e49853a392414d4b3d8e422cf24d1c9a304fd3a9e1898315862a007a752c6eb04be152413f8581134703d44d14ea384d23a86135800a9d3f0d0c34787489d3b17a450c4ae18c522b82665c43519953a6e37185490b0d332e37284b508d11d7e22284318886002a081c4311995038626884cb020603843af4e9990561f446d485629d2f179c74ac1910b592bde31c8af69d27148c748c33b0e893a3e3498e8d86721d0a745c74d1479210e2a385490015082639a8a4d020208244c3401b8036210c31e4e898ab636a26e7c4371b9e2b32022c04518b13a1e12882a5050d3a1607a806a9d071d1462c82a09d031a8c1ab4db9854e36e273fc5090e6527b631989ec9b1f0fd46c74e7d8a260c8c39c4e7b8a6239ec0a98e7d1cfd215e24083fd08fd054e4f6885702a539fe6608987035607ac4cf4e7d82fa309c2c94e7b82b2054e0a989969cf30b541958c40953f2a7c22947d580ae1f5273bc093053539d62f887169ce721ec4338e718ba21bd26f9c7210a961a2c6f94e6f8d0e1d0a736c5d30df5286e08980968fab17541c68a1b0fa939ae6c3887a9cd32a742384e6789ee1ca2732c05704f1398e04982a080ab015413c4e618a2229da711c19f044a388a72ec42b1cb91f560ad87d50d8e27ba72fc6630e693976284847e9cb70d045804e598646268272bc5090e6d362e2f48d8a9cab105430d4e538d1a14743a4410181fe040439b4e518432092a727c7490d661d12726c2d71c81392e25186f69c93088c0cf4e478462300a722c3510e4e1f8e51987e886531f8c1944e4393361bd271fc74f1c7d39060458a669c7f0cdc3a14205841e0812719c1391c65081610283509c7b00c44cb4aef8fba202c5774e3b8e96296a71cc4f30e5138de21284f308a138d60ab82709c6704c41384e3184e207a60f483509c5f19dc3ab4e2d8bce16b2715c1df061538a63d881609c4f0ff42c84e2594621fa2711c21d0c3938860ef86249c3f089c1a54e1d83be0d0c1854e1b863e09441528889111a1f443ee877104e22be41434b6389e614245b14e1984a20a9418e807d051134660ab8d18874314441d0847c9c2f0bac70ac5e90e29384e0508a8e94e729cc1394bbd82b62ef23eac15b0baa1f52708c19d0b65))) (q (q (ReplayFast.packedGroup 6 0x42fe21e8494a17b1c6c28e84eaa177230c4aa8947124e253c47888a9074a2f340bf807905663f4c41350b990562cfc85b8563a14a158a85bc941123a24fc85ac3a51605158e2b18bcd11aa056c45e50b392a6318c4a249c39386319a858c9410cc624fa78cc2491e3142be0bf900ca14f157c4a0891d1bb624fa7cbcc4d12b2252c4a889431246429c7cb50ad926a300449950ab8a9e1b82854c959129640344a850a7874a252a852ca63128214e449f50a392a222fc4a1895711ae42862998b0a954f2a9c39b509f8f1e22c284ec91b1216129444e509b8e46425c84cc2f91b9d425e0048392a12b31343b443e987d2207a849c9b9050d4246111834aa11f044c020809c9b4f14cc6d34ab189e624b2310c6d50bca2ac230fc6210daa187a637c72118dd283e2dc8f13141e1bd276fc71f08863b7a4d8c4451361423641e8832a1171b6c2a18499092e104476c50898cce164a7bac5391ee9421e21b8dcf17a613b24e0c47108d2013424f89c0a10b2c6c227842512312e865d0898ea107164450786f8a0ef1a1c83b50458a86063482250819466307283fc5430b5616cc2f1819ca0fb150c2f1907b82ca278283cc495092e0ec4044802ca0ef1c643a450758dda019c7f550738a86178c2d64cb9858e32e2838c085009541be2d589b319e941b63a78742a0d7020c1794b8d8f1e18a45c65069822e098c833c30b03e6078a821c5230a4241940cd90670dba0994821506783360a84828849318e14196133802d03363f1a831c6af0b0104a60948364a0c31f2c11a505f831e0a8282ec46f142e01aa82dc471015a11a282cc2db0691382e01683ab1c150d261a49057810e0a7a716c67d1c5941561d7800aa0a7024c8105051a09e3f1c8108d932087410c005504f8692398a826c2630531412e19e802ca0930ec4823c33d067e00b24bbc54312ed41162f185ae9d9b012c07a8ecca0870ebc2d9504181ea01c2052c0a5054140fe10c86be9397105408e89caa07b0244220849ca0771a2c344802ca07319fc340802c83f71b0435c81fb049140de3d8877ca06b148c0498349004e2fe42d48e0b093a110400550338cfa26ca818cdf71101302638d8c08a05f1d5c3a250158d0a4052816c1c9038e07dc125502b8e321a343a44a038a9a002a165c2cb001e280a814c19b068e3efc36a85aca04f10141d950258dd605a413f502383360d1c14c50218d22407e349802ca03b03e42384e0b990210fc24e4e01802a12f405e420b868238020c3c1310416079c0c34d618cd6382a1f3c3e71ac1406e16b8a66a0330cec3a14e078946108c7038fe6a02f2f743a190158d0600b2809c1930539133e27984cea0232f5c807c0f5003d3eee69584e89c7b2b34695c0d1003d06a6102835104e238c40d48187830e3eec0b04209863e163c29d8e3c83d71fac43d888906a20d4c393872903d608240728d2a859312d45c942b7856e22541588892856f0b2415b88dc9c7b0a9412887351112221c44687d10fba28cc3b8828705121ca43938e3104e638cc07383f11c7940363318ba315f5402e2f08ca30b5a3e140a18624994b16b465285ae83bb077401650098d261d0a803c199031617e2802c4351235400e36b86db0c3a4006100864c9fff0d04795874905420b6c62c4ffd8a662b7431689ce9ff71b5c36d86910e9210442d94ff98e861d141108ff7882a00b27fac6791fe719ec0164ff19fe222e42e3893e9fe316e42e988ba9bfb108c6fe8e4a932b171c0bf89950de93fbe29885b90abd3fb627f801e9fd710d425b846e9fd30af44bc4fe789461bca5c4c4a717113b4e2998ed29fcb07f40ba4fe3861603ac06d4fe185b632da7efc2bb1b113f7638f861a9fb714747ecc51f00593f5e3ae899f04a638d256ac62d15a936d63a18ee10541268e0b686eb134636d2567c4ad159d3f564ac831f12013f4e4fa89931f961b1c1454fd191ca05fc49a4f5f853a16bc7af85ac9a4300f404a41af835e34827e7c6dd0b5e314c7e6c22503393f2e0bf85c90b2939d617387511ce92e961d284a91bb62e942414fc98bd216b27e3c09105413f160b28c729f8709a40054fc1800e025a7dfc6930e913ef62ef85ac879312b42e8838d07913eee3da87ae9f732b7446a4fb780c2012a7dac6830e813ece0bc8f12811f023c0054c9d993a33527d8c11900953ebe0cb802c9f5b100c20e4fab822604641854fa9884612845e24fa7868a1d12549c72515262a3a7d2c6d30236047414d4fa383de09227d0cbdd00593dde7bb84ee9f3f066c2d64b5f96be2f2a7cec11d0d9e16b42d5841114b93e6e37388ce9f330e947cbc66315113e564438f9394662b724fec66313f93e46626872698c714cc6314f8f840205d27c6c38d074a16ec5444f8b868a00b27c4cdd10e493dfe15282b911593df66228f7f1e0e3df27c3c01d0a053dfe7bf8c451f0b102c1ba83e09f071a3c0164f7f9f063df43728f811efd2f1e2988bc69f071b8c4994f81921613cc4944f7d8da21b947be4f7f927224d448585b70a620e347644f7d8d9a3de220fcf790806107a7bdc3971ef313bc2728f7781da140a7bacd1316a93dce078812a9ee3063c14c4f6f8da61b3c0ef89a49edb03d418b4f6b82aa09c27b4c2dd0616050c0cf4f6782363b827b2c5210d1a1d027b1c68f0e853d8611386989ebf04644ef4f5d8692) (ReplayFast.packedGroup 6 0x42b68b8809698bf00ac62f4f97927a42b47cb518583360a62879d1531c912a6e70d8a9a82e7096c16990f30dc205040b9518384623d6a8c0ccab123545fe37a82c722f5420e48d8935126e22dc4678539210545f685f8c0908260ed28bdc8b31fce22c2660ccc10b2945864ad8955129e230c47889270a720ad425383a522c21be2841c2c1074a420a8bcc29901560a828bbc0e506ad45d620883b4a2e718ac35340418082002a511c43d144545c608d917083e707cc0a65107a20e256a8b8c11309cd33ee67d89169cab1c7c1ee8e5499df33bc480516f9dc20a7a8b6ca83126945ae00982f10385228648f8b251141456e016915b00153b7645b89391dba23e28b4c90b1236233c521889ca2cf0e942cb516591da23a44758a8511c1458e33b8746a2c321ac41b8fcaa2bf0bbc05b515d874a3f2a8adc6df032a0a828acc079113931ce36f8c730ebd455e5938ce8a1b7436c45c5155805a31c40055153807a002a58bcb17114d2bc647388eb11de2bc447651518c360884311514f91ce23441558272a29b058c0a6514b804e1a7289dd0770a9630dc737851f0e7634345ff821d005943a6016818f05320a8416d90e8a26b1a4c0c885b2a2431b4c890506b85420a64835800aa2671b7c150829905a20112890c19b054143864b1896b11893fde4a3895518ce260c5e54c7791ce23ac63b8c60979f090435f4397a276110c1b983970aee44d2275c4eb0cb2194c4a444eb9296198c4a843978e4644ec7fb844313960dcc1b6836f09d60e5c1c0839908c63fb44ba8bcf22421c8c4ba8227044616cc39183191d4e438417c850509dd2f3e2218723228a2f3a890c30f069543b687682c8a16717ac1ca44eba27613ac2bb872308860dcc89944eba2763fdc1b9836d072e13c41c085b521660e6422e8c4d0be644848638aad09d53fde1b9836f08861c8c311821f12fe0c14277811d1fed44862219121092913ae4a289530a6613aa8a2c3432273147401650b3a2760dcc1b78723072e0e647f6914907320e5c8a0839922760dbc1b687230886272c8a28009000e16d489c82632166451a89cc75322720d2a8a2c4430e460d0c8a2802d080e451a8a4c1d90c45451e17c84eea28b0d0c1a2802d0a3a1a0c20b51438bda0e528a0c30f1fd9272e08e89caa27f3a8c370513d8ad61b824cac8f111b609444ca513b872e0e4c23183950ad610dc89a51398056107481f456390ca20a42b151378dba154c88951358e4644ce17a86e0a2632dac6ed512f8a3242fc4ef8740a25b0bd47a350bf8a3242fa895c723043e07645ff862307ba1a7251bca37219944a66448b58a24f0c14277512591d618ac47651238c5619447235121823a145c52e802d044e16ca88fc8d716ee235288ec87b10ea219c50886f30e6a256a88cc87b10ea219c50886f3127a426c2568e5f121d445616790f2859b096c16651138096002a86ecc89189e240a81fc227207d425e0c985b2939700a408a8bd309dd13ae4a28ec912ad0e5e84b84eb0e3e0e5c2b5821f13960e4486e9119221a002a4e5c9cb023a13ac38f83970ad6087c8818ff72229272e275910322250e5e1cb84eb1aaa272c88a511b91da22fc4808e1b11ad0e5e1cb84eb22331c7c88bc2f91599434e15886f4872f13ac38f839721a60bdc31151158e3e3f7430f86db060a13b2889c71f09ca139c36d83050c45439e08a800b088a13a25a0cb411cbd366e3af86e09b0708c4328862b1b3513ae84b8d830e4613ac888910d21ea439c00551118e4626c4218910f8e4626c487a84e49b071c8c015875f17a6360a886c02d081a3b12885c00b1d8b1c8c2228ec49e1f1c8c78751099c6606a2883c95512b2253c5428926a20b127424a84b91b29342668488daa2070dbc1c95101927224d449b88e521ca22da87fc4ad11e543f62508926a1f7256c4a98925129a397c1d28b41160543e64aa862b12b113ae0148bd309d543de47f8e5f11f942ce391833d068210dc85986e50dc20dcc00550b38a0a0c641c090ed218e42ca87ac36f001543ce12d827e9f3325144a98925129a18b47cc4a89874a2a22166c2cd02e542ce859893ca1e318b461950ef8ea21e1a876c517005942ce39b88891056219c37990b2a1bb00a486e50eb86da0eca874c041012d2e964738941127e24745d2889ea1cf110c6c14ba788462e9a708c5e91c2143960bf899c92d725ac47782a5120525ae4b1896aa197432c63387371112219c37a90b28dfb1bf437050d98a3a1d7c272478388461e0a84dc4ad1221425e84d909721ba00b439190d9212e1c8c17c9086a1c316d487085f1189a1dac871cc110e6d1dae4a389590ed6319a870cdb90e6e4344444882b0ac536e64a388db11e2230c4a78c691b712e9603c8ba4a1bf122c1d950dd823a045456684e70e3e2f4a86dc23111f5432636a90c8a1b3154c10f50d783b6053286ac3431f15434e39186db1b070be427649c3928e270c6c150d1917224fc4a088e71cbe2d0465a4d839186360c48246fb990e1bea867c44d0e69087e113821f0c39433664386f4932b230c4ad88db0582230c4a7895b132a23c2865c827135e284443587370dea256a275c11d022a139e27386d709d5432636c814ca18f259c49d50c58b6605143704a9f953e1bca037c0bd017e03bc03750c38a72164a860c9130846248a7e8cfd1116d)) (q (ReplayFast.packedGroup 6 0x9747fb8a57233d318e2bb82b50bd60e647f690b3179f07644cc4b5f84422bc610e85b2955b147428f900900590ad615a8a29987e15da2fdc95f127624e4379886514662ddc49b42b58aee46f41c88fed08ba47541b9836d09b2135c28284f1072e0e042da8dbb04c60ad462685f30bf628a485f893d15e22a4c53aca5711f128a628290c7145244d47ed4a29989a24f45568a28856b0e5c2bb84d709b23fb46dd826304ba11748de839123aa0db428283810b6a0ad485f8a57235e1d4c53a42b5872e15dc26b84d91fda36ec131825d237a0e4423284ff08ba475400384f1070216d48638c55056a14747ed841d0d0a2f3c11d81d11b9a08a40bc8b5f0bce2e1c8544b5f802a3c3405c90dd18c623644a28903118218b456e8db110f50ad68de83970aee135c26c8fed1b76098c12e839123aa0dcc1b680090a0a13c41c085b5127a470c01391dd0bce06742d98a570c9e3c3415a8b5ea3bb24f48638f99970e3e625afcb5f1289470e2bb8fed0a5a07e452b8753238547568de85771332472e0ec89f0a38f07647f651bd8aee0e5c1c984d909ae3fb48d0d1691d4236ea8b4c26903aa0c2a856cea3227915de8d08009088615dc88750a785be42b284ac5170a3600b26d3c51b21d91dae20a869a8aef46841b784430e4613b40688d2f238e0dcc8e5876b072e0e042da8a571b9a15dc28e8519005a47548de91690bd242546d3826321d142564678f9b1641369e4728251212a20cc8528c4d1b4e1c9c43d882b214d45a68de837306da0e0462691810bea005434990090b661c1c38486fd03363acc12e872710f61ffc8b4457794ae46841b784430e4613b48e3850506e6472c3b591d507320dcc2da85770bc217bc4ba893d238a476e4448b3f220147661b9836d00120e042da83910dca25d47088f969b4f25448608da71285475e6268889110e20ac51991d323ae250a8e9d1d318c223528ebcc1d128147561b986e51625474e6308cdf1179474645e892111aa2444451842309421f528e7c71b0a3a147c3a191cd8d0a00b28e5c71f1d69471e3b585eb073246841b784430e4613b41b991c70ed547268dd802ca38f1b943918b12a33f434485c888915fe47028c8c71f22a11dae8d084430ed6002488742cb917a0b2c4514ba792a6253448a89250a72198c5d34a7586e60db428b851b083a29d40164ba7874a12845d34a758d021afc10b85b29453254c4a289570c5229d23b5d1a108861c8c1b784ed06e63ad43b58519145216d48638933126e24ec84bcc7b0de5318e379886510c620a44c98c63123a239c44f88d100f23cba514c3730aee467a3b5d1a106de0dcc3918eb5088613b4514919101a2471c2fd83810a0a31341b9836d0b6a295c393876b10ea284439991c50c9e425a53ac953128a255c53a8c60a38f1c8c1b984430b6a15dc2f18975003e3a9c49e8505238e23644a988c111de255c58a8e1b061e240a8e3c505219a218c508830f238b1cdc8e08b151fa9464651491a106de0dcc3918eb50a0a0e042da8c6723420dbc3918443237a13b2514d191145146fe477831f1205464652b8752a197063c1144c77895a1bca593c9111242270c5938fe6938724444a4892121363aba4b4c8d115fe235215ac9c318ee25a415882b5115d31de86586f510ca20a463b9191063e129c47a4a2994524684221836f0e4634bc27680d1237e00b4340801f03f2107435f51bfa38607e400f4a299d4e46841b784430e4613b469783731d6a46fc068850500120e5c1c085b50bee24f47f290a9238a00b420e852d047e1afc3278ee1197a0a8c0e1801307020e6452b8a29235d47168e18245003d470e20384150d7d46be8d790a921c21bd48658cbd10c6465c3318a11238323fc54788eaa37f1c8c22191bd85fa44f275ac4431d6946ee3a58bdca27b15dc89e51b78e9619dc58046198dba1c8c2708618a36b1c8c8db84e123263a8418581d903be007c07a800b236a44328dcc0f5009546de3918eb4a32709a48c951b58236012a8d9c51f04d6036470e910ca36322ec33188bca35f251c57f8954a333322437a4c679f2221ec43a882b1422319c869c4eb0e652f3e342874f179d2c5e58b8924a153254c57f8944a00f31347214d858e463eea6b1c2690b6a07cc0bc9007061e434c87091990dea42a44358863106e28446b18d84a1a7434c4775199a1c21bd4432886b10c6219c5198837142246642758735232e430c8d6c8eb063e23fa8ccc94f12aa466486151ab991232f2869c95321a6255a8cad195221e337488551a981b2002a8d3c0d7061546861ca91a1232a15dc8d382691739469e8ca91a10aee3a845ce51a58e4626c40054f0d92a6250446a88bd1e1a23aa8d0d1a10729468e20884150b653ebe134854f1f5e435a8d0d1950e4615dc2b58393210e03647e186e0a33f0bf47a3519d84a223b43c788aca337094451349cf8c56273c60e4d519aa21e228ccd199183a25628ccc6530e6207ac4804fd59faa23b28cbc8fd063e23a28cac437072529560688a54a327078418550d191ce23ec18f90d0974b2e944a151918de621944148c7718660c7c47d862d11fd463e4d7887d1f212bfe57f8bcca31b00b40ca90d69387270c4ad518b983a252a86bd0d700594626253891ea30f3f748b8d1510d39434e60e887b167e219c4ce894d21a623f28b2d16511dd) (q (ReplayFast.packedGroup 6 0x15dc2a2903d174e17b414885b5188a259c2a286f310ca28cc50a85870da2383c0164a1590b22ffc3278a15063200b484180d721771b7c1855083805a035c2749083187d40f633d81df17fd31162f68291188a15145d386e90b0e21645ff867b0ad6420a622c5ed05221514261903d0b0d130e21e8ba720ea00b406b84ef1e0e311424e8089098541d610f8bcea07b10f45d3885917fe19ec0168f4b81ae3c5e61f84e899833c1c24e4bcf8cf63dba5d3c3dd0cf23f722bbc57712792e8e2828f4a8aef2f3c2bb85050bda16d45d3894d12a624943318ba316a52e9e2da850512ce24d4379886b10c620dc50888070e661cdc53b8663124222f46a483a517ea330456d4105974e3f4c43288630ffa28cc50888071e2e1ccc39b89c3121e462448f82130cd2108c6748ef7020a1ca427d8d5713413f4e379917b0dea12b416088c89e2f284440387330cc6270a5e7c5770a0a17b414885b5087a145c28d903d04ba3f4c83a8c57217625344608953201a05fc4778bcf01b2018c78b50bb8de6219451986eb087a2a7423880632167210c3704fd38b6a15dc2828fd2a07b3f4c374903d129a23044a9900d02f205fc47782631e1e210c8258fc6a07b24d481e8c57126e198c8d58cbd1c9a321a81ec6f310c6284468187329fa724ec7a5cc670de6218c5088d059a0a1cca734c663126915de49e85ed0aee3a9c7344f2388d23d2c2384e69927616d48638fd31269330608286c5085e33022bbcea7127615dc21b86e9207a17b414885b5190e433443287cf2166234c474825121762b344d88f231cd142ee2788a369e471ba47f5804d04ea053c7914e698b6a43344328a330dd210dc1488d2d1cd142ce21b86e9207a42cc866503d9e1e0ad62a38549056a40f442150b99b763fb2859c86b106e2d72856c7850f8e08da841cacd03fa3fb27fbc95f126a24ec7e9c9370cc6420a2bbca570aed3e661ed800a9f2f07f400f4e9987b600b2633c4ad12152d7645b8937196a23922bbc93b0b6a17b42bb8bb904ba0a445ae89b1179d2d762da85ed0aee2d746334bb9927a2ee449d893512be420c3988663164d15de2f682910b6a10f461f89b109ca13a478380d11d321bac2bb8f239086161a74cc49d092a130c045893d1d3225344608953120623644778a9b8cc62a6a74cd199150221ac8cb8837235a3f4457d4a8199124664431886714222a023e0c94d122a230446c88ef114e0a9c128817f0f810b2e45e88eb02fe0b2a633c6f322fe43fa5e7c6eb10861b842c3844302d2002a5dcd0fb19124664431886714222a0449e4b1395f62484593873122cd2a060f590f68aef05bc00f4463929a23044a9890311b223bc70d8e5e872f07f418b42b59e0e2a0400542918e460e641cb8577056a10dc23185e11d7e1b846aa829117712b4e43d882b216515ae06b802c89b7110c01680d709dd0e5e391856b086e0a442bb83971ace117424a84f10b6a431c5c3893a872f0a442bb83970ad610dc7f68ad309b6319a569c56b072210dc1488e9909dd28a600a915e8ad70a442bb91030ad50e661cc8a288ad70e4c2218f7689a722c40bf88de87330a442bb839909a61c6c23184371aaa3afc58984ee8733134c38d839889a7134c14885771e46359c1648ad3072e0e042da8f971fda2f3c2b54f238aee3fb421b8291072e0e443918c671d330364005826922792b4e39184d3052215dc2f58d67059217c475f8d5508ca13fc22e8463086e13c41c085b509de2b4c00a897501ae423c52b812b01723a9c85d90d1217221ec5e5893695a7134c2f58d550aee3afc8a48fec92d314c4541457b8e36393a269c4d305220e5c2bd871b14ae40ba2bdc39709a61c6c1488e4e8ac73f4c43a44d389a6158c2f9456b8e462b4a2b1c4d30aee3fb421b8291072e15ac2bd83911d4e1c8c2b18d632352319a2b1c72312d24522269c57708ba10dc148856309a6359c24a4da79e0e12522b1c7230aee134c7f684f1070216d42b190c71b4e3e647fb4da786e60dbc8a4456394ae15dc2698397070216d4753914315a642a48cc85631265319e27791691b7609ac87a4ad39fda076456986dd0aa646a46dd4ad38e463fb4311896989b64682269c72307330e4421b90ac856b17841cc4291945215dc22e82b50dca2b4c28d851912d2135426b84d30a0a13c41c085b51d32359c1ca8ebf1b4e126400386e12322319c2f4829114ae1d52148c7131e460a4404a82e51fee475c8e24c678b6a14146334c639162244448688f3171a2322569c577187e318c28e90eb072e0ad44b4857709ae134c27883810b6a1b9474c8ad30bd244ec75f86e1189a097456890b3a3a624ca569c9691d3215dc7f6846509fe117415a839709b2135426b84f11b761b748a48dbb04d6098c62a8505070216d42fa8a571b9a2b4c17580ba95a731348528ad317493a662bb8fed072e136426b84d3227a0e448b48ea098c715dc61f8c5f0aee25a415a84d709a63fb46318e990ed6476274cc5771fda2f3c631c57709b2135c1cb91a092d30ad42bb84d509ae134c2788397070216d42f585f10bca359c75f83990dca42cc631851b21da1b848c8897504ba295c6dc90d10e522bfc4b4887b117a23ac153815b1d3142ce3a591ce98c715dc15a85eb07323fb42f88ebf0bca136426b84d3072e0e042da8c630dca141427889751b76) (ReplayFast.packedGroup 6 0x3c4e38f8f871dbe26c449a81d90016154c13481d7229a193c7d94a0f8c9e05e40c590e1141d383e2a98e0e9773198c5dc4e59805a035c72acdbb0af138f638f80d904d63c64520830b0a36077c0164e018aa609a463e4da384d63c626cdc87b03d631161908c449ac703742fb4d5382b634ae07382789a373fb471e4ce983f20922613ca5711e5081e6138735040e083c0d5485b8aa2216a337c17d0cde3c4a658c1d9003d0fb651988290c720fb47f74c5587de1c92622cef91cb10e3e1c786390abd2ee67ca873287af32c41eb4b2798f61bd2080c10106a52c5e0ad8ed2950320f45198bcb2106274a50acadd127d037639180dc896712b4259889692e3319c379488b907e222a4adc083001515c629d85908ad310dc4b8446381da13ba20dc5791fda354a10fc123134104162b9839881bb16d410f85690ae204142318dcb1d4e285452b8f0f01ba189c540894d12ae256c49289030cb21c9c6f1887d10ea08bc116885314221a9473e8e6108352a06313872710f6219c4b386f2942b087c0828627142a25344ab895b0cb2295c4ad898b1e1528562da8a570c4e438472144dd8e6e1ccc7ea8659232d118e10f810504021922082c21f0ae215cc2b4863f0bda19144f18a570b6a137475385050c4e118c7878104932b3fb46e7410593e203d470281051279118e231898b1912390a4c5d1bf12b5137675384dc8af33fb45664463932a2a0423144dd81a216d426e8f0f13e22b345dc44dd81a216d407c84e9159a10f47fb916089073a9c2a485470bda16d4241831906820cc486a851d001626c42789129129a230448188d911de285439444839c9e147428f87c10a8e1b7442180d91b760c5c07c82cb87c63b12120c5ed043e155c26e82410da21b4c37485790dd6120c1a18341068a068c34a802d059614744c5814c89070a442da8e4f0a3a147c5938483005a2f740ed874f0616034418b44838a3a147c24187c18e9e3e82241c5190a3a141418b80d101ea03c418584ed03c60f8c10e8007162e0a84039893b1236431c7e98863100e33a424187c1121d2c5e25e850518aa28a458b8b139fa62c4c49a8863100e431c26987c11a82246a593c519097a14741db851f0a0a36ec06c8c1709c20dfc00581d5029a0c3c8c6817905de31547008b13162f23644778b171a352c4e7e98b2710d620dc49a85390b2a1f061d2891a8d2b44344d842cb952a00b2120cea70522161c0a784dd0bda087c2da885903fa05c4002826904821d3c1cb80d101ea0c2c39f8341068a1b8456682ef084210f404e90c71c021f0416586f3123621944358837126a14e46af88e504a24574455424182e22164120834306620be486a8249217a1a0c20186be848304f4134830b01a2035c1cb8241005a147434a42418d0a09041144a959f32436226ec4dd0dd230fa50ac17f10f61f74743469d8a3a3ed2165c2cb12911a56341874689bb0a442c381fd14290efe18c8dba8623284449a8e5f126d087e1488311077e151410f84dd1529087e2a28269167a078434a83dd17fe059c00f869d01a2087c8c94a958ebe2a54589800a89bb395426e821f1747047401644dd9caa461c1ef84dd09aa46d2589c26b01b23c644d884ef2256087c1ee801f188a00b254ac3df06fe3f7420991868d2b2cf40f0814d07ba2ffc112869c88630f7c00543bf88620c444ad8955129e2564328853921f242042da8833109e21941df44c3952a1cd2218cea706220a442da84310d9e1b6c2a3854909861414869888910ce24ec5d186f312ce127c845915308dd130e36e84eb10863c644d8831909e21dca218c4c3062213ac14885b516261a5418c87351112221c4338a33107a10c44a6895712a643ec29c862b16ee10f4841860488631bcc6958d630b0e05946cd89b108623eec6cdcfed18cd358e3748c669a571bcc0b585870da21ba484d82f909d213c42568b7712252c4e28290d31112219c49d86f31746127c21b86e908d2161c0b58fec8d2b130c14886950da6161c0b586df05fa368a34ac695127520ee2218fba8d2b130c34a81650af2366a34ac6950522161c69583148d2b130c18882910b6a05ac6b18dbb0b0e036406b86d10dd20bfc18781f90d2a002c0bc84eb21ba063c01683db09ca0dfc27883ab16261ca234ac4eb0d2a16d411490dd03720a64016800b05b60f6c41d8096a1bb438437a886510c628cc50887351faa30748d64b1390f6446459f886716264624379508389e20f442724f1981b226c46dd8a159fda30fa2bbc0eb003d130e2fc8311862224f218ac6d10da613a46dd89f0862324ec26185770a8a17b414885b5062a14142a2903d174e28540ec885903c2161c0cf86d32106047408d82a1190e40f45d38cbd0c9e007c188841d1e31420e5d38e0fa07a00b250ac9990c461384016811d23263a8418544c38aee15142f682910b6a285426186eb04ba161c0b48e0e988b046462244c38a8a2e9c81e802d0986249484185870dd224542508ba7207a00b406b86d109d213c43698da5174e40f401680d703b236ec5ff83190c9e4474394508381ae053c42c81fd02e2007c8418269232603d471e8fab067e0cbc0878a290f81130e2a28ba7207a00b406b843d09d2420c2c386e90985420e0fe89f0942b15dc2a28291142a0c56375858702de0c52707c75f1739311607b804a942b))))) (q (q (q (ReplayFast.packedGroup 6 0x5fc2b14d139a262a0a838c43d09d213947839104a0c3088c0d2503f928619644a350178052452a294c5490a513fde1008586996b32d449e4fef871a245a778c74d1de13e6609e800a82e70b4c3738c5d04b605cc3708e490aa2454a7adcf9310652a26499838d127a24dc31686631512246a74fd0b1128d339625189129873344c7e54ba7967e165a19dc33b005908b6116865d1eb52c4e0b69114932300a4013869890bf1c6c3468c388c8b1ba427f8fed1b9633940f88bfe8af7043c08c80be8483090449d44838e361a72120c57b0bda037438d85b51d3e141428e851f0a32090432284831f623a9c5894645932200b2120c0dd0a3217b4082871b086e1ba442f8ba7048219144f18fed142e381403284c09d3f15ec06e871b1d3e3e642418ba704821ab486a8746974f2e9c06e4f9981ba15ec38d8e9f0d3a120e06e871b0d6a120a74fc71b0a8a19dc31f8e9f1f32187443481e1005a3ede38d83451f43368c0054f23936600b2241c48304812e9e38d848290d315145d3485f886e146438d85450cee18fc30e885f0dd20f244344e3f82de3fb41e4499193221ad45ee499183be1a141a1903d1e46187a231c71b07ba25c4231899083eb0f740fa457b8af624ea5facea711b125c66148ba68af703744b8874f1f4215ec852871b0b6a3fbc7db893f123a129c19886f310c6201c43588370e9e2d4c1d2864f0cca16543a38e3f0a0a2fd44734fb79fde03744b8874f1f4216d47db4bf597ea35244df4fef8af624da7eec33116013ec61a09016942b193c10549718b6a28544b8857b164f2c9c49b4a1581ba28547d8857b0b6a24dc4998fb7a18e425a50acea714293ce626c90b8942b03747db85190af616d450a895f126e38363798b2790ca28cc56e8932942b03747db873f0a32147c28e85050d6615ec79c8863100e21ac41b88651466429406e85b50bee431c7068937142a2c9c48e88e715060e946a48bf50cca26fc2ca4b278b6a43845934e0d886e1c6c13190e91b760c2c0168fed043a13b47068ffe9f6f3a9c7db4fd38b2a0a143c54fb781ba16d4359820b21c215ec49b8b2712653e8638d843d1f413ec621b871b1f43146477b869d1c9e1a1401685190e36330608c8115198213ba79cc5b5218e1bca78cc03d012d15ee2bd80dd0cee1ad477b86270b6a431c6094eb586862c66700800a8af715ec21b80dd0e363e847f68fbb23661a5428f8b1900151a562a883df1d6915ee06e86770af62c041a18f188af719dc38d8f390d2a007c0688fb103be3f6c2bd46958e360d0c1a2873f16323e6461f869500153ec65ff86dd06153e8606e8f398cee07645ff861f07ba4354791c71b0c32393a78cc3451e271c6c34e802c9def1c6c28c874090b7110c42d4e41810a002a707c71b0e7e449a706c00707c5371e07e8124949f293c72f4d6391fa0af446941f583ea346a107c43701b209ac1074ce784023fb265acc01127117ce1558aea83af07840a640dd83ae03742f94c7b99ce268202dcc01124500de01b805a97731b3c83a41f384d207ca0ebc1d71279140e07b8502966b0944298815b054e32d4214883295f7421c7024a1d81162872214c8290f9e10a440a4aaf966a3d521ccc0e50469075e1cc81d701ba283e499893508a72ee449b43f784ca3ce21ccc93b01ba0e6449943c98dda3c8a1ccc5b51d4e0e6444488670de61bd48638c570546233c15e82ab11f2390447243999d4e0f2421b81d701ba358c0d385b50e661cdc327831907ee1bcc432886b10de28cc41b8771153a0e645078a57126a1ccc3278737063228cc700821308921a84262853114ee0fb42298da115f623e2229c319086e1c7c22988cb01b209ac5fa8dbb00e63edc00f4a0f8e66193c39b831914662a74700871f1c7a002c2a883df1dbe388484a4453886e1c7c0058a9d07be371c50743f79c021c7c8638e3d001615441ef862503ea077c84a8d1a87331c7c1cc8d551b8e30a21e4c93b0bfa075c06e86a10b6a3a9c229893f121e12b4379886510d6218c41487fd14661fcc5088da11df21ccc39b8213155e1de4422867107fe0fdc1e44aaf95ee1b1477b4453926616d4633897110ca218c48583ed14661ff44148531071a2abc57181ed08a6233a57dc2bd0e520c8c40f802501ca418228aca57118d114e77c81550ef2109c3c583bd84de114a107c05f20e1075e49d80dd1266083c0eb8c6d0b6a1bcc2da8723126e3e4c41988870a2a2f2c43d882b179a24d41de8b028a2b127c21b8505098a13c42728f07172646245818e5f1e4e0ff423b8514841f075c06e85b5098a31ec49f90b11282243425686f310d6218c41b8a1115f62c0c5a98e5f041e0ff428ac1090a2931ee0eb8c6d0b6a25c2636cc7b126d2c662a98ba71c1d283e38f855107be0dfc58c8c6c936315441ef81f483af14142da81d70c82346c6338e0d0de5075e06e89331ac626c449a85051a360c4c0ec8f130aa609a40eb914d14ae283a789c5051a360c4c12284371f321c7c00580d904d63c64277830f03fa0f743a9841d0d7e40fc7fa8fa1067e017c0d2916a9a371c7c68d49b18b6a358c2828c670de621ac41b8f1310c628447cc871f187e26c47dd8fb11f6707840054fb18dbe1b6c38f8bff0c46193c271873506320c2a7d0c26b1e323ec40164f998e3e15441ef8ba7207a136a7cac0d109dd) (ReplayFast.packedGroup 6 0x376c2cb893702f23874795902d11ca003403d8a0107020f32252cb3f113a0aec8f184a494032cfc40587dd0fa238645a7814f0b0a14bc2c8859314020e9c4dc4599919e2b5c2cc85c9116d16668e18ad71216114c2da8b3f10161f7421186e30e4624f454488e505ba311c24f912b074a25d4240852f00e616640bc8a08a3871c8c69ed1c312712b5e56b8b3f08a61b8c49c85eb1a7a2d4c49b51e38a5e2a0a8d5c0d106152b5e4678ad708a617bc59f87dd1216108c3718723127a2a24472912b22da14bc4ba4a8984a20a948d58a8895af242c229872315ae470c46b4fa78a3e3e9a56bcad723121d2c49c4ad78fa21b8c49c889d0e962b5c75591dc90bf151470e885f23c343548e7cdc50059424e31b8c0294d7094418f82a52125114e467845314d632d287bc3451b8929ae53589329dd300b470ecee904d6036470e4dc581ae452c8e24a6b88a629ac49a89390c6643dc6e251c5804e147c7c68fb6a1ef20ac5d44f8d87be136a535c90f11e6243453589129dd31c8c34781df1d6a15446d8c3df0c492c76391851d1ca60f7434689db0ebe43642778f870c9a0c1430f4a6b8b6e18cc2988907131e08b443d882b167e36c443988b102aa10b446f82dd1e5605e453549719f0e1932216cb3f0fba094470c878d085a10bc1d487610b22196c3c44453919e246c4b891c5127a114c4858933084600ac014893511f214c454488e504c62c74278910d0cf224dc331862d1f1919e639183dd0cf2283c4ed800a88a7233c8e28ee918be14b408b811b023a14142294ff384d636ec7b6804a9ed3098c14d8f690541114e49e891b121624cc49a84230a62114c8a588f915122394131829b05420b740cf4ee9919e246c4858971238a24f4499893508461c8c29888f9151223941318ee9126e283c58e84f11dce002c0f090470616380406b8ff2a1d31cdc39983190c9e380258ec42316393ba613187230cc618b456e8ffd10f621d40e6882b14222d2439a88b706320c2c06b90e89513094418f82a521ed283e2a88ee892e347148e78a89127a103428286d10d9e1c8c507897101a2477e61f84eca39f246c8e28a890da21b3c7ca893d126a24cc39186d11216108c4e88b1d8e5221ec8c087ff16392746278893709ca198c1e889d09f2b1c8c1ee8f9512e12a268e286d30da21c8c544852d18be045c08d811d187e0c2c6dd84ed062e03d402591ce951347143688f4b005a3eec4858935126616ec54451dd84a223927ddc6d11772190461f8fbaa3b31c9c8eac9330c5a24da6dcc90511e20a941288947129e230c6dc88470c4e2ee27a5c7231e95473e7d983e30012078a7d9c3df1f65471639191c3a3761d2c2418fd90e9646ec8dfcf8b0e89016e02d891ca37b05b475291b58396071c10b81a49a7f151469f51b390663f2a8d7c347232146ae1048df0a34323ec56b889ea33f10743604f6386723d8a8c9c33923231d2c34287428897112c139518d8576224a8c4c2eb16cd461e0fc86bea2ff2b5c44e407f894201fa0a9c5bd02a5372629e8dc89fff1c747ff4f098c523c2283ac00520e9410e1a39042a0d304748344bb98d9a2ee24b4c5bb12d120ee391883aa2f71c8c6d150e58b86439289bc551226d40a63499028899f1094267501193e240427e3c2671f8d424e144807d00f6424a73dc5bd1cf52b4e55b8ad2a24f151c8934e3f886e38fa8b5c72f2389402e2a7900aa2c3174c79d47d9854a1f621f3c4a107cd2f4638e8bd0835f16f40d74eb78a223ada83ac26720e908b62db822ca0871a4c82150c58a9e4312801c1e1200541a601390689f6316e47934f398e3a3ec2322c5450c89118e28e846289af135c79c466f8b7a19ba26dc72309b52ab638d8aaca1cf0474873512f8e3644ba89bc6db226d435e13490d68fab12bc3ea507d801241f27ddc7211f753f3e0048fce93e71ba44f94eaf89423aba294c6eb0a513ad63478eb4862b1b3418a45698dda15a28a4c72122912a5638d8a94a1b31c6c86c510da21a3b9a8a2c11d2289404610090109613153c5844fc58a923f127b2c7191ec934a61608d28a2bf066c67a4c6f8aa631ba13bc34d04ed452e390919292d709b44b54c738db631ca86fc41121bd409612f9024a2871bb446740458922011289ec36f07c127c610089f0a27719741028592a26b196c4c346678cce060c86148698c7e21a2895c445088644a40b2800aa2531b6c22189e09143228447450b989721c52361d0b912691026361840908391a7638d87410e8a1a743428cc0a24f19242bf511d8b92170445f4af5885e2bd2752c1691d4944663a6871099ff0e9c4704a4382da0b8c75281cb038e08fc0d244a580ae12943ff87d1148633fc13c4d3d8e3e151431f857f0b02440c69e511585d61c5a13bd0fb055e224203fc3a508461f44405878d04ee3abc240853b0a7a014c083807e99ff053c67f4a2b8dce28aa87fc6e705a61c423eac2bf0fa943ee15282a9112937466e8898e99831c6c21e8cc1005932d64998cb5126943de3c681eaa1c30aec02b8d4f9a9e07aa86ec5bd1da542f6298838d0d9527f6499893d116e23e449b89fd11c942e6499890b127a233c45b893711ca2cd62de8b34a163172445c5097923a232c47a88b3171a24825fdc8d111562fec46350818e2602dc25f507581223922365c6cb089d1f663ec8e868ac7)) (q (ReplayFast.packedGroup 6 0x1c8c76690bb09d13bde013802b0e460884770830b038a03441cb4ef5801232ea766cee703b6074441d800a9cfb0e5c4f24e6b8a8a07646e586229b8b4234302405b80b6247a6dccbcf003d33067538e34979f16140ff857e96bb09441528a728d3b1a7406b917b2296002a34ec02700523e32052c2eb188d00365e7800d014a14645ae874b0d392d7638d85191efa35b437f8ef70e8a0d0c1a089df16ba33026d1c4ef05f230225e7c00d014a146438d8bcf1cf935b601489b3068a37144c84bcf801a029428c871b087a082c4ba8f4b179e34f62078f78979f146438d83410e8a082c7708ed91e561c2c85f4b5d881e2b525a2c01d0c992a6e38783610e29274613580d91d9920e61548b448ef70b9c3a885f10e21029652b80a48d87022c16f8d3d196d140e2f891da81ef15247ac40a58a0603dc00680a51f361b9c371877b0d8635b428285170a363bd46dc802c8ef7029428180f70ef61b8c7cd91d910f620ac49a88b7126e24cc3168b488ef700346b69095067a2f3a15ac935116e17245ae40a59d4e24f43bd90e10ef63e54281800d04c63c3c052890f11e6225c45888c90b920ad47848842856b24348ec815b1cd5029647c8503119e098c0068935113a22dc49b82c500ae172400784af056a141428b851b181e4034016888902f20cf43cd80a4856b24d4391843d056a27423bdcf950a06003421e84b91b461dec7dd890f122222c446f8a9b11911dee47e88dd115e23fc46386630a7209442e482a702fe2d0c85788390a0a1f843bd84969f773e540068da3097210f449a88e5119e24dc29c844a9f2b3e548708723001a098c507843d1a66098c784800a9f2b00342818da31f2a141477ac8f911ca22dc77a88ce9f2b003425c8723087a41c48f184949773024c0164503927a3a9c2814ad5887a4414277450395aa140c07b85f1001a10f45dc90e109720bac85c8f9b1f2a23cc486891111be2b7418f8251054a351a7cad0a511ca23e4225c251063e0a945128a330f9e20542258728977300347ca8d6d0a0a145c28d88f911ca00b418f8bb90c4e438a6b6c6cf1f7635b27cac5f1001a476c8704d3384d234ca56ac935001a03dc16e8f7115aa1b3c8f38d6d0a061c8c21e89d09adb10f47ca8f4b00592b5649a800d1ada140c21e91e70e4627464858933126e274456a51e785ba3dc484a45038a0624f2521d1e7232e1cda281c00d01ee17c437191db0a06004c52190e0a3d310f424a84971e0e4102870c90b11f2239444e88cf063e094487051e7981e47028f2c9e30afd476e17590b88a071b8c21e826305ba3c3c7b885470a92002c06c80910d2e012c19f8503221946f62f782e323794476499893909d72b8449b41f1a23a252c2ed88ba81ef07c465a80f7127a13ac28284dd110e473e519912b927240f660e893689d7003465a903d01ef098c00684eb09721d540f8843d0dc63c3c2a3854900160364048804b16ce3924169912b01ee01c25b3c2dd16cd13ae65a91cf03e21d54371870f0b6a17bc49e91e50a0a476c27551e5801a1c8c21e84951f66478e7838f76a39f003465a86e31e1e151c2a4908b238702440054c6398c6244a7b8c263067a3dc25a0cb41160546e615282ad11552bae1528aeaa2573b9c762851707c53c2606c843d1b46024478444eb89d6465c2758c0f235942be47e88af215e23fa820cd9509dd07c675381f1196940f63918e7c9fb307fc0bb4fb3887a125478384e49f4f30fc7734f09a082012a73ecc3f20e138d610083169553022c5544e0f83fa05da6d1c2631a2a0b7c65b8517208d35b639182631e1e0b74507855300161a5c06c8091067e290469eca5d053907c6006843d0dc615145ce8f0f049e1d540f8890f11e62324489891711be196418f82a515e61cd426980a12312225a0f8c6e30eaa00342a28f0f087a2e741278935119e23e449e88e503e20c7c87082a515e622748c48fd09a0f1c3c17484be801b295c0064cd1805a31ee3918fa695af0d041fb4a8b84b21d82535c8f3121a244c48b89111e1222c239ccf09116d13ae27587389403108c54548698a3e3eda252c5c31c8d114e00e8648801b3a9c48d89351216114c3718723001a193c46781f1127a129449c91bb0e9627242418fd8894b23e43278723094a197432d89c70e4e151443d88750fa21f7443488e504c60d0469d8a0f163121a62118251054a38643c582730f1214ec29e8d6c83e3193c37187230cb233443318d07127224dc31f88690b0240f430d861d005a07c406b8fb3003e11141358f4b023646e23f1c7e30e59166603d8480801b003447c44e38e4615141f390d50a3a1a341ee874113b618943af8e0e87cf387472991ce801b0034444887b1216114c39183e7127a1c9c2528d3c87cf1b8c3918e7d0e661cd4730850506320c7c19088e5130e098c6d187290e4e3be427883f10c4e267c0f28631107624dc0058b9d167a138c8a5400d91f2233c2cc85c11216003459f880b0fe21f443ff8423127a280445b82b9074a12847578a8307420f9c2cb85130d8e05f471a8c7a940324f459f857110161f7421183a5094230141d0859700e629ac0bc8a0911c915c61d38570801b0034467485f80e63012006c59908a6242c2e084a5001a391c45b44a58c4e18ac42f8936801b1a8459f880b0fe2108c37185ef094a0bac8c083a5180a) (ReplayFast.packedGroup 6 0x17945f780d71a120dee3918c3f06f534263818177001a179408583190e463a9c33a81e1082e16b430e8bef208e05e4313832f191d30de61b87248fb31f644724c8f8e4e30de472887b0fba23e43ecce87119d1ce670d87348e0700340bb85e50e461d7c381867f23ce16ac27783ad23511c0e0bb810b001a17947a58bee8d3b179455d857f036a1abc3884177801a05dc20fc54d0a9e0c567d3800a82ef05dc0858319001a1f6439c832b062a105c20f85e90bc21c0a20fc00d082e10848e8813d061a107c49e8939126e239449985330ca61cd464788ce883f1b44894441787ba342218ac10b0fb209a40bb83190e460034855841f0d3a1b8c6268ebb127a105c1e88933127224dc29986530629105e00685e90e4609a485586e3186e16942d184169d7700348f384e51c2313c4626893d0e4a21d450891a70e691ce63ec8177005600a40858319001a0d2c0cc8b1923a217a42f08d09127a24cc49c89370e7223e2684c68913b530de13487230f0613942778f87060a3c4258cc40f08162c223ecc1770056042c00687d906562c6420791e70816384258cc75f0e463de234ec723001a0f7434e86e306051f6608581770e461d7c0158029069625d43718fa716311a7661b83dd12e213920bbc00d02ee152c41087d882ef042c0bb832f065a00b20bbc00d0d3a17842f4810b063205dc4998a6b23b221ec49c882b09d505de006869d0bc217a4684826903c23aec80185a3029a07f475381769d771c8c00687831e9600b47d78fd91be51a760858d09001200345f78f4b087a1a741d98c728d3b00345f7832f208e0c643aa800d0da21c44151843d00123a9c75d90030c9e0ecc2d789d902f21a7439a88890fba3d4e47282871e2f09444674ebb801200148f54d098ebe042c17c87231e2d2fbe7878a5d13be16b2445c2270d351a764ac890511b623c434e88c2862b181444587348447088c2d9410b8e46003408585e522f62fbc21e8d93154a34241348ac5215600b406b831497df042c8bd800d0bca1c8c6c98ebb005619fc8e885ab075a002c7cc82691c0206340cc81430616034452b839b0bca33a45f789e31c6a275421086e723b221ec3ff880b121633cc026827f05ca246c4728bf1113933ce8c08cf312653aee00685e50e4634240048269158a00b406b830b02863d4a74cc099025a047a684d17b001a17940058443187e33c639184e509d2035c787837500152c663ec8ad5801a1d7c0058f7b131b0eb44c647d99b2600323c1c25d13a91c0e4998c4d061a3f3c8ec410b94ae00340858c3f087a1c8c77384e509d21c0c1d88e99081e4414584800a8e071c8c21e8ee709d2364c3c186e701a2035c3ec83971f5e415424a870318e51f6621e872309d2034406b8ee71dbe002c1cb8fae8f071b844ba826920aa4412085c723001a042c2a6854f1f411a7611887d8821730fc08580291a120c54068812b0dce305c8bd86d30da22b54391800d0d3a3a642728cf10016102c8f386c913b22c643818783002a3aea684cc3f02161c8c74c8ea30dc210847538cf195aa0034085869d127a24cc62687231d323b9c0058ea319e2102c27380d1003e0e5c8ec81f310ea06340cc8a1115a645ac8408731071a29aa678c93d1266313400689d916322adc47290811a120944393887b15a620ac3c685330aba33c44885081956e23944998c6311f20e3418f91d70e693a66015802908863a642724ecd91a209444734b1983322c245fc8299081e429a34ecee70d123b7c58c410b987e042c36986d10dce3d2c18a80d1025645ec7cd86cf15aa1c8c006869d09ca313401689330e4e21ec1cb882b1f5e002c1ba8c731d9a1c0c3828015230a3acc3c1919d1f19042e006917b1b262b5408584f1230224cc49c85cd12162f141c686c51d913f3e569838d12153d466f9802c98e716bc2d582250d35042e391810b07660dd422184e482172b5434e917b0eaa1c8c0068c73088620ec4ba86e109d20074127825d0216035c8478c17005a3b3400a8fcf0f063d448404ecd8bd206442d74c738e460034751800b0dc247bc34d8ecd18e603447cb469da2f6003434e8edf07664554345802ca3e3194c48851a79a0224f20cbc7230b5a065c0a191a7005947be39185b322aa050c8d347838f0634dc7c6c8ff189e3e3269bcd3712791e0e63188f9189e3e3449c891b119e22dc3c18932a3c70b746204f0f8b5e3b842d54ad58e46003437185430bc2478c21e8f0f01ee1b84135800b20aa16bc2d58ad51f9e064420783df0d35478e00685e10a8647bc8e891e70dc600342f08c3f23c547be3aa917b0e4646aa8f6cea705d946ae371800d0bc21c445028543097e0b948c48c9123d600242218cbb23561b828f5c543076646344f051e7881e102c2d551e38e463b9c27284431f3244a28e8c5ad082616ba8d5c39321d63f3a8c6cf990b5d451e2079146a317214443d8b1f16ee22f2859c27723190c0e27780d9060642ca870c0d702320c5285fc02d1ee30b747b84a798e4629e285dc5390c0d42c62e18b1ea15f2d7446b508d929e256448288f111b6230c118817f0fb1323e1288c8e8c9315fc5e78648a0e3462c4a4500d88a638d253cc26b14f13df68d58396956b2ad47be4fbb839a08a27cac91d127e239c8ae88b89f1b47444a04f7da16224fa7acca1b06153c2603c88949d9b))) (q (q (ReplayFast.packedGroup 6 0x1c8c56a46ff86863efa036c00d0d3a153c0858723005a1a448e891e70e9204f403686e322520c0a036c69d005a00342a7810b0d2216ac1d891810e461d2418c91d1027a063420b91e704d21bfc37389d508420be427384f100da0b9413f804d121631344c28cf280db313403682a30e5a21ec44087ff0ee2242c227838d11f6250c86d83508dff1a74016800d0a9e042c34885ab076202748e8818d002a1c8c3a48319082e479c52f86ff0e02216c0688c170e0a04ac05bc70b016d216e61f84e68e0b034460b812b01711c0625f8bb28dff2adc62680150da23e6c37f870109ca01bc27883d71f1a1c9443d882b0fba1cc4676909e8d3b042c391800d1b260d6e005822317de3efc01642238d220eb42d5410b8e46003408582230a9a153c2a5835b01ae04742d0435b84461b3c006835b0bca1a743828751140d1c1634e835b001a1794111854f0a9a042c38285171b2600b419e90648e0b14b462f800b0822101c20a910d0b623e1c0c982490e0727c435e469d801a0d6c2f282230db61b3c085869d0ea227ec388870f05d2364c25f848d13a11a7600682230a96153c2a686dd0e46364c06c876b005610c661f82ca86b70034111854b0a9e153436e87230e060d6c19582d9230a002c06c906686b71c0c00682230a86152c085850506b617a41868c4d127a476443a8ad3142210c21adc703001a088c2a5854f0a9a1b3c085835b0a2e1a742458a9a86b71c0c00682230a96153c2a686dd0d9e042c391852d18be002c208841501b216c4833819d06b628f2381c00d0446042c381859f1b261c1442d851720963f1a42dc00d0446364c0858c5f221a1c8c11186dd001a152c2a18d9301b2153c0858c5f20ce0c6470847d58fba2baa3b5c34b20cd1c16085800d0446150c2a589d28e07088c367810b0e061044296848b1e051c0e00682230a96153c2a686dd0d9e042c391869d0056105400585b101b2419c1a582930eaa1c4234ec69d14ba222c2d8469d8d3a00b42d8800b043a29e234ec76b044229e400545a1804e30d226fcac5005910c63998703071a29aa111ca5700e3042c2828723001a01c42f28177044600241348ac5005a035c08e830b2296065c09f864f08621b4449e8733110e28cc8ec87270c4e338a218c723187e2c12111c00d021601c42f281770e461d7c3c182230cea342400f80d11b862fbc218802c8447003439180710ebe1e0c085822301ae318c00584df06ea31ca26fc723001a042c0388223004e035c08e90670da641a42f2875f0a0a16ac2d78c3f0c9e06742768cdd0d3a24f4399888714664762111c5e502ee2fbc111800b005a1ce453c42238bca05dc0038e3c82ef104420a85aa80e305dc0858723001a01c436f8443087a137c11185a1004e0474185914b02861a6c6ea45a1805a076c1858227076631c2111c75f00e305dc08585050e4600343c1807104d242ac37182230e0a168406b811d1f4a452c4aa45a1801a042c0bb87230f0601c413490ab0dc6088c2f48e0f1f5d088e1348223004e035c08e914b0d36065a111c2690e462fbc0168faf03b63df2038c00d0e461e0c0bb810b13da17840388eeb005a035c631800b07be34bc4b8861b0522168442d4071801a27b42f08723021614146268647052201c4834895480e300342f480150bc21c8c3c18177021614b40168223091641541d78493227e09ac06c804b0e0a3dcc07a80bf00e1088e006872302ee042c2828b5f044629e4005837f09c21f52775d0011be5088e44582228fab0c2c13187d50e4d27b60bb810b0e4600343aa89ed0dc61b841358e3d0a3646aa71ec52d20aa3c3a4f6c177021600344f68eeb0a5a3c3c5f78e3d20a93bae4f687230f06042c06b8dc398c6002c1ef8c73987e34ba631c11b023a3fca4f6c1770216003463989ed004e317c39c8bef14f241524f6c72302ee042c282802d01ae41a408e893d22d6221c51989ed186b3a8c83349ed989a0dd46e18d2e88631c8c34581df0c4a29e421849d38a0a25563ea8f909153086c10b85ac8fab21ec43a882b142245ac48b895912aa2b844a34739843a08842d64177821600348d18177005600a439186df0ebe137c0cc8eea82ef00340858415082216ac2f48ca30a2e468c1f9802b00521c8c3c18739082e06641a581768e730034391810b0822105465185ab081a30d401580290c8e0a444c6800b187e4432398c91d11ce27b444f441f924e236c47889ed11510f5e3ea88d682ef09a439184c502860c2c0688ab7189a1c9c43a8a1110f620ac18b81e502ee3f5420f83d70e061cc47f791d287af1c9c43e883f10a621ec4158c6313a6300c27d84f921b60f5c8e9441f8e4e21d4508841f0e721c0a0bbcab702ed107e55b841e8fab244c8608943114a1f5445f4a6ba3e2244a0bbc17714d533b64158cec9d77243476691a09a130764320861c82ef05dc3818ced871a474a4e9c1771faa1a9c86d89d3235a255243bc6e3179d1ce67ea8731122e33ec87e8bc48e631cc48b5470399da251a20fcc6302ee3f5484b8c031f52436a1acc6e3197505de0bb88db083e23420bbc359083e256448281771185107e39a888710ee446a1acc8fb128e239c39c88b882ef18cc6ec410b801a107c00681770bca042c3818009158a3424014867f154a47442d58199204e0d2c3a883590d8134260858177001a) (ReplayFast.packedGroup 6 0x135a2b1c20f0dca10dc2b18a3e90d30d1c3a445638e360d0470e8d331ca629e220dc2b9111d0ce621b841a856709944e2420f856614644f383390e9635b443482c9073601cc25a81290dca10dc38d91e91f6615a410784f1153603dc052884300161b841c8824f1fd6013405588f915a6158c4a488e911a618ac53545638ac63dfc5394563918a22ac88f91b90ac52b4e85788ec95370b243728d671fd6013454d48698dca10dc38d8e1d1a6621a254dcc4d14f723e447288cf09c71cb412882a51a990ace15984e3147f24d419c874b147e24e2535c251054a1b9421b8715020a29aa1f3c4370e360f9a418c83121610ace09482b311f10f9e28e868d07ba07d4277855123510ace19c82b30e9627b41f34869886e1c6c434802d0aa2147434681f493db10dc372871b1a6627b470e802d0a3a1a341ee81f509de03645ba40ef825603bc079846c93db00a48e243e78ad212ec3728437189a233c4f68a7b129223a449f85cd054a09441f34a7b886e1b9425d8c4d0ad2233c51f89ec94d711a423784f1009a28ae6a6872c93db252c476894312a20a9412885bb07cf2bfc5a58de085670ce43a581290dca10dc38d8013056628ac70e8d33034a29ac49c89351236239449988cf131e09dc2e085310c6621ec11683e690d3387438d8869001600b406c89ec94f347140164a6b8dca10dc12e831305c61b847f6902d0e0e225c2344a2b945624d251fc91b126e44c48954a2b86721d2c49c891b126624dc7ad8dda85670ce43a582b31d4e239449a8933119e3ccc45b42b3929622944768923128622fc29882b2940f173c76449d58b6e3b222b4c4bb086e3ab467384bb0dca0b942b482910e290f9e6d5815508590d3e372834e86730ce41f3871b13aa45143a049d58d1a43524aac4bb05d915b66aa861f1aaa15b43124339886e1c6c19c851d0e8a451c3a0434f897637a219cc33919a10ace15986c9069d0ce65ee8338912f15b414843398e362f6c38d82270e8a146444b84bb0672017c372870f1bd210dc4aa86e1086e0edc2fa810508d213546508fc292ab210c2fa43398dca1c3c21b846f067227ea44bc71b0dca10dc44b86e1004e193c1138ee10436088453c87450a320edc131895492e31b941c883590e1a41724aac0130e361b9421b86e10e8a14644aa825d04d2002c4b8864713aa0a4482e870d1fca070a4eac01313a33f940e249718dca17bc1c88877224d2556282843704ba09a44b8800b19420e4426a8954912f1c6c013864f044e3b841108a791086191c09487450a321b7474188970dca004c26b8ea70436089c77b8e85052238124aace8508e1225e28288431d4e25c219cc6e5086e1c3c082846e82531d34094833906cb1c6c28e8a5e86731c6c3a681291d1e281a094c71b13aa04a444b874d0e3600b419c8ff914f104a638d89d5147e0d944aa8f3f0e9a1c6c4e88a6b067208f43a287430a0a14643278129001615242fa8a2a82530d943a6871b1e7e225c4aa8a3f13a229ac19c87450a323b5c3a1821b0c9e141411e8547025228ae515897094d71d3434c8b32947f2dd41b24a07912e00b21b2c6e5086e1c6c3708269086e0d9438d86e51ea927ee323829093db147451f43658e360d944eac51d1ba50d9638d88971e7e1d344e883651ec600b24e9c2b3074a1b145f849d1912e1d3438d8ef1066e0b6428c874318b245ba1b2c8971e7e1c6c4e8802d047b0b9c3a68339047a1d141b280f118e9274638d8955112e3cfc3a6802d0672002c3a287430a0a1464327821b076e04a4515897107220d624b8c1f1214a2e9462688b7126a23945a188cf106620a45a441298dca10dc2fa8ca1020a1354238846901ea1c340944955912e1d3438d848312a90ace1d2817f056601e47018fca92ab464c01648978e9a1c6c28f8e908d171a2c74a485b87663c3a382c6e7161d1c061c983588d3b1b9c53d43d783260b747af8bfc86f7479c1ba8f0e82171a2c312406d801a042c036851f068a41dc05bc0d70a3e00a41bd406d821601b43a591bb1e2501b6085800d016e01b4380869d000e3e9c28e83d68e030d042a7819920423cac2d6870916011a7608580b700da0d041318723001a1a7442d851d005a408c38490088d3b02dc036810b001a1a7428e802d0d26002c0cd84178a9a16b205bc10b0e4600343a683311ba6402489c406d8216003403685190a3a1bf420b80b68dfb002401683b30d2631c205bc10b00da146404e800d016e17a400a85e10a3a1c8c01683431c3a1d7c00590090a9a1c1c384878300de24e47c6890b183a21ec41587d115c23aec46840b7821601b428e800d032e02dc20bc00707af00b470e8430832f153c134802d21aa1a4c0cb40b7821601b428e8723001a02dc2a1800b0ebe3c3c3c1802d13ba0db42d6819106b102de085806d0a32460404e851d0a0a1c8c006802d0d260d0c70e875f0016314c580854d07360dd42d6878302f2064400a8417016e1c041eb8f9b120e237c60d8896882f1c8c8ef40b781a2305c3828dcd016d0f5e55b8c4d0e023e6c393887b0fa233b475d406d82161c8c00686ff1f4e01b42f485e110b6153c134802d0d22297c20b87490e0e1c2437e8319087a02747538c4d002a01bc1eb8f8d1266255447988b11bb223224aacae1130644aa42dc00d0bc23e9c6c98fa7001a1c8c08586ff005a)) (q (ReplayFast.packedGroup 6 0x105c369856109c20dd4578830a8ac30a442a6837f09da16940688c2b003d105e21b83c90a9a431c2da89750dc23814127804d0ac21a9c64386f31e1a27044328f9311a10516023871b028a1bfc5e88691008e00b463d819794ae1d5a025c4370e36012c1bd81970a3a147c8758ebf1e1d0dee3748543072203dc75086e0832f1c6c37f83951aaa105a025c047086e1c6c02586ff0ac6065c33e87410e921d3c1a2802d04460dec7f6873110421ba407b437b8e361394773837a8e6300b48638319086e13c427f8fed02562084002854f04d2027437085ad08ce1bb4467818d145225ac09486f710ca218c51989930e6217445e58f0c8253254c4a288c10d4e14cc5e585d5025221ea410c00b01b213bc201840b0b62067412282010d79088e2a682228ac71c6c37f820b0682098c3488e5886f7479c2a78a94832f012c0238197086e2f44348871b0dfe45042b584e8832f011c5e886910e361bfc3ab8cd08097011c21b871b0a3a147c0cb837b028a19f4025802d0e9e1cfc24183c90e06381423485630982098c0cd91788e071b3c369873911520c2c0688e350df7107435e4563886e0f248638e0508d20134260805f001615343708e97049e15842b186a792a618b44a245618ac2240c47d88ff118e428445745618ac2158e4b286f710ca1f3c8a785d10df63cdc4328a331f71158647788d923723782241cfed04761074381437b8a3e147402386e90a862f3c2c28f0f1c7e05c47ed89dd06cb0644839414594ae011c28e851f0e361d5c0a2420f9276233c58588b6825320ac4338561219a01ae0ad88d8808f011c107851905920ebc1d886e5086e1c6c58289ed1042002a023c9ed008e04a438d86e5086e083c2a186e10bc22c143c1826b00160e4443b85850afe0d647f681b51e9211c4716845300d504a610786e506ca38ec0948d55041e1c6c4fd837b0dfe0e5420bc54d0446136a1bdc129041e147428f90eb1d7e191c1488f0e86cb1c6c10780470e160b8e1b28c7b028b407c0254129841e1c6c094874b090619f463d804a82531c6c21b86e5041e2c1402385630252051437f837b08d211bc62684f1009a0b8c2b482eb00be2bfc0ce8709082e24044b888fa882f2b4c353864f082e002a171c4370dca05141bd846908de01342788129189a011c1518563041e1c6c50182e314562392501c2ed0f0621760318d9286f7083c38d86ff008e1c2c5704145886e1b9410780470ac60514234846f009a0dec2b4885d228a2ab242ec4f1189a011c151873f09ae093c396887b0fa209cc467437b886e1b942348fed041e04a41bd85e905c61c3c82e873f0b3709ac26b437b86260bb20a2c51f0a3a1c6c107870b00961a4c7ed404b97b600b2023c20f0dca10dc38d804b06f6150c2f08d4307221b8422e9087008e002c0a291d121d616ba1bdc4370096355438d86e5041e06c42cd845d160a443c86c90eb06f5166e4fd871486f71c6c21b86e5041e2c146aa845d1d8a3f6c349834300162ab43838c5286b71c6c3a48115160e13bc1ba8c52867315341d941b18e96326a025c20f0dca10dc38d8b050096150c2f08d430dc21e0c43b8711097609ac1ac8fed06721cec8398a950a3e0644016404b86b6147428f91c90b360d6c5a386e5041e147428f8a9b0e3610dc582804b0f062174501404b8ac631ac28f851d025210dc38d81b104d60364016804b068601846de41b18e3610dc372820f160a147c2b181291fb61a4c1a1900900161c1c2a6837b0b5a05e40d88d3108e106c66268ab709e21cb443d887d10561efc4298937127224cc63088f9189e22dc3558231078a06c25a3c6e5086e1c4c234873f09ae09ac12e905c953717a470a87110e7600b40c88fc90b62153486f4a798cfa27221adc5630b36004c53c835b0e3610dc1078a9b161f1e0c56ac85d1b252a6e38d84370dca083c582856302520ce456a8a9a8b37158c10781290dca10dc25d859b1c2a285c28f80151b9a3aca582c26921552a6e00e8a9b140644b254dc71b0dfe1d243488a9b00592bfe107871b0dfe2b861b28cd086b7083c38d86ff02521b9421b85e90e221d2c816818d15aa002c1ad854d044613fc6784ad5886e001c13580d91f6e026c773846100950d6e38d800b0a9a0d6c1a28a9b81ae3a6253cc59b041e1b946ae8e150e2a3a9c372843708de013423484f1025231342b1820f0b1641741358f47153614bc53c8ccf118e2ef44574a7991ca313c515c8cf04a228aa2cdc563041e162c09486e5086e1c6c25d85691aba385438a846908de313400a84f1009a166c2bd87490c9e29e454dcad3120129e63538ccf12e323fc46388af0a662ef2353cab7231620ac5df86a68b3703bc7594563841e1b9421b871b168e1c6c21b86e5041e29ac2b182df05ba0b4c2cd85431a7625c4005459b8ac6166c38d84370dca3afc4ba459b85a60b7c10786e50e360d04131859b0e160d9463d8a790059166e21b846920ba135c8bd45638e3610dc372820f0ac6166a53cc3472011158e10784bb1a86158a535c26521551a9e55b89370d4e2fec86d8a3f8f1e22da4e2c1932059166e1a0897504c6153c14d90231436419a2b1c20f0dca10dc25d8d5d0e2a191c1488469041e1b9421b871b068225d413184d70b361d22107c5630a320b2425a820f0dca10dc38d834112ea0de48be488f84c6) (q (ReplayFast.packedGroup 6 0x1bfc70e8203121624e44e088e5126e271c29c8745148a1d5c1a6830d119e0aac4bc886510d628cc4298b771df2356c8b984f904650f9e38d818f0dfe24d21a3c93b031e1c6c1a184eb068e387428e83e7126a2a1449c451d8e36063c1a1834d205d12f625e89388a33011c48544eb8d0a1d220b5c9e502d6007a25ec6f310ca20a42758932868f063c38d86fe831f147c28e802d1c3a063a19cc54b0bd21a2a0c7ca570a3a011c38d89b90d0a063c00691910e96179410c919e831f3a9c0c7420f8b8a174449f418f9276146428e891b0672011c4dc85191216257c342820f068e392c0c78964841f011c2828519041e218c4038970831f098c0c78ffe841f26e410785df0a862b143af871b097a1bf63758b20897b147428c851f1372083c2ef85431e1e43ac3428bef158a3a5c38d87031975083e753820e8863245448890f112190ce600380470861083e02385191372147c28e871b0dfa1d7c19c83430dde083c131819b12ea1534835420f85de12f47c689330a6618b410744bd802a12f47b98eb28673179c19c49b9808e01b475389b8938724dc4998a3f119d26e628f851d0a321414023834313721a4c770895f119e242c49d88f913860af413182a112361bdc03991569387257c467890b127623e48b2825112de246c4328863084628cc40390711abe270a4e0c5c50bae252a4dcc343135b1d5c5804971926a242c757891a92d34474485485592162c3448d4843804e00ac83b854b17dd2096030847090473fc437a48218dee358c4108afd11a1105e20b84ee90432bf456f889e868f322437b4195868e065413282a08f8308fc86547318ba622fa2e5c96b12ca2362241c34720bd105e2058375160d04564c881150e910f9e52b88fe8793253429c8651139d02ce2a18f468097235c2e588d0808f120c0258047048202cc20b86771a360f9c320841d0791192e2a28bce87cf1a341ee89db07cd169621b84e91a5a38122b5c9691265120e24180b30ad61a348f0456b882e1692241ce1d0165105e059851f0a3a3ba21cec5390ca218ac6e28dda86b70e9403c8bf1073a301436286c9085e196c2ca89ad063a26e2059c04712763a9c05941c3848630ba059c0b32282070a059c1c306b63fb427880b30096120c20b89650e5221ec2b1c8670dea13662e28934882f0d0420b4483808e10dc38d875717a235b43a283411ec2277c897840f093a12dc820435b83863fb4187835a879307e435e435b808e431c0e18fed09e20d6c24183410791120e059841707933a9c1e444178e36098c1058dbb0d0a1a0c2b543c992ca28e21adc0470eae0d6c1a08ea7218e259437b91cf10c90d6e0598822847715240b385808387070c21b871b016613a406b901505f21c6c0598748838710dc38d80b309d22954023875703861c6c21b80b309ca13a406b802d081e0be43a3423984c62e7a0e1c0b303861c6c21b8a5509d1070e025871b086e02cc2728f0709d208e434281c31f66127425b8c09068e36520e1c2390096011c120871b086e02cc272802b17a613a41e48685005603440e14239808e1d5c38d80b3028b0d0c3a240b3828a012c023824101663f6c28e8685090502ce023893b028a147c28e87c1086e1c6c0598cdd210e3b1411c86e9072203dc0054239886e1c6c11c86ed04ba3afc370423981a2051402580470482147c28e82391e7200b439d81c3883a070c00f4239828a012c02382410a32431c28f851d12ca1bdc4328a33239a107400f8fdb04763772059c1450096011c1208519086e0f2405986e91c0a11a4260806513c60e5c2c140b3847202ca0e1c23b038508e63698519008e10dc1e481450096090428e851f239a107411c801d038608ec01642398e36007c32580d10d7a1ae439f830b042a3f6a0e1ce350d7902ce28c8047086e0f240a2804b0482147c28e8e0508d2130482d8065016a02cc52390c712ca1bdc4328a33038623ac56e88e68387007c20e90c712ca1bdc435883710ca42948e681f51f2a3e4c0e141f5848a072c0ff86bc83872524490915d117905160e184d91fda147438d814521aa45a20a2c04b0a3214741db814503861354650851f082e00b20e1c1450dd2012c38d81c3020a33741c890871d8a034400f800b02ce15241878cc10b01070e0a28fdb086e1ba47028519008e11a4260805f0166019405a804b0a3a147c1a1884314ae36e43ab801f0bf22c040b582391dc2070a0a2c0470096258428c90c7189a304c49d404b80960514343854b0a321c6c37f81f51e4505160258519086e158c2a181450cfa177c6048aa506b62fba2b1c145009619f40238519086e1c6c37f8563136600b41d8849d092a12dc4128d95012a13a42bc800509e2208475385b50bce28dc09446b781aa2c1a2d2c04717a1166e2a191e717a6192215bc2b70ded0d6e014835a8ac317344a244e18ae60a4219cc693032216b40e8c3390b61012e38d804b0a961a1c70e8fdb03ea3e2c83b404b808e1c6c02585b5028a177c2f381d10ac6393c88b84f11d4e04a48638b86859715344c6802c83a3012c0a284370a3a147c37e82cb1fda13540e88fdb082f0d0c2cd800a83a319f42a691451fb621540e8823b0d6a08a414885a506fd0b2e28f851d0dfa105c165800a882f051402585e70bbe19f402384370e3615348a28fdb10aa1d3c35b86b50522) (ReplayFast.packedGroup 6 0x302637291da980b13e4317872487fb29dc33683fd0b2d2fee32890b09713178c5c4481b90360fc43bc84fd03da39921b5c42b0a12038423e836b07b12fc615e81ea8247048c11a41ef83de07125c4c5430b5d26fe4fc85bf08562b6c1d28b890a1626fa41ac17f0e6a2bcc44486c710692fbe39a8df711192f6e72e850919512e3e2158b8e97a33b3c4044b8f8a122e3a1edc25107b52efe122840893a705fc153825100f2274c3ef8f2e977b0c7c15282511a9d2a1e3898a870e2926fe03d89bf0b2e165432e8cd69347096c4d1441d883a07ea5d9c089010a137c0054ab9883a2ae25d2c49302363c3a5bac2e504b62d5c65b810f1ee52d7e2a18ca31f9a16ba5a5c6c9058609ca509c977075e064c2f1854323a21c0c7e3800b04ca2fe47e28bb892db1964509896c968f40142364b3785ba311a593c4390dd20e4423889f10b0d133e3748d168003000401984cf1aea0fe41ec4b218a022f5a58ec435097601a42b485011d59260e392898319bd2c4e65183af0a861784632813d036a1c02586c719166d2bfe00e8500957f15341b68abe95f3242c11c84af089d2bc648d842312152b862848d4095bf33ec02387d8921306742d847d992121f644834ad391c60c7c47b49098fb2242255ec4f311e52ae64548abc955f01b46424a198be228621d1c17f0746196c2cb4aad9b763db23eaca8f063e1f544444a9b8e462b3201ec4b5086a1b9401e846f072a001c1b68c83012a046c24a403d896a10d43728a9b0a0a0b244f3803d1ace417254dca9b0f9a284449e84b50dca1c5417388f915572a3c4724a9b896a1b9438a82a3009a233c8ee8272947f10d424c8495023628fa54aca411a412a1646788f911ca0c7c5754a5589e2332a523c4b5086a35ec4f34a418052046c53f82c8947f3c8404a4a39886a1b94237905d007a001c51bc9e722ea12621adcb3f10161f74254835a9457022c0374a0d827a3292501c15b0b9e18cc6d549fb889212ec6e08ab8873f0e7c1d18988895f12bc44e49ed8bd21c424dcc6d30d9e24624cec54b123317a41eb4353a3ce0f8a10fc35106a608ac10f452d8236149e29380470a5921a64ab894d133a254a06ec04701b91f66212842312311c6e36c86d517fa064c7af404f85860954027468b887210ec005406980d20b9425d80f1018117ce204802b043634922e9c42512610d6e2e0835a8a3f08c428cce2506a112ce18f872903d622043e887dd0ee209c457c8df087b70aec18f8cfd07271f740f54347892a126429085230086002c016868f18850c563468687076903f607f80fd05110c0e347886885c718bc318877c84071a4c3a040ad896630ca023c04700da02b20c7c375076502b6056893a81b340d482740b781ae2c1a056c04705c602dc21e818f0e3602b469e820a815b011c17180b7087a063c38d80ad066234f460440ad816e063c21e80ad01b2125424f8a0d00e60b8c38d820318121d14120c6830ead080e18c82030dd6233c4b286f710c6264c2f988e4840710f40c7871b060603dc1ed83148283150c2ef85aa81b30b8c05b843d0406063c023871b0826102c1d883ab080a30245e884e509de0cc41208f870726034418a89e30b061af40b28248815b0b8c05b8047015a1a341ee8a411ca62c744ed80d101b20c140058c29133102b617180b7087a063c023851f092a127c056833118121a0c1a340ad808e02b475386ee815b02dc0c7843d0a3e125450682e30052146438d8aaf012a02b4058849f0ba609a4370814104fe259433ccb270ded174e023871b00162a541ed8f768a3f0b8c05b843d031e1c6c209840b1b45146638d8047016e10f40c78f7b05c600a41018d9907621a441658315218a1bbc18982f91b490c560c7804706290b8e101802d21ee0b8a25ec18d1c590d1e49c83470979118e3a48e2f0e8910c63a79162832f050c0ce40b7816e063c38d81970d1a0f745e889db0ebe118c27786cf0dba036433c4197832e0d14101802c832f1c6c0c780b70e921d1433b819685570aac4dc40b794ae02da158c77d0ef21d84345807b1b1902de05b893a82d31bac58940b782d2011c101818f0e36082c1a087450eae1a0c05b4169923623940b4851911f20ac449b8ea713d90b8e0238203016f02dc016416992361c6c0c782e30cfa1d241a2804712be080c21887d90b6a00b4111851f046605a40bc89651c96218c4c983191ea5147e28f85d11281147e28f85d111f5147e33e88e504061c6c0c78749068a00b44b78865146616d40c789331796174c27888b71dce147c54a47d9808e257c171893711f21bcc43189930e36063c33e8749068a0c641018e0d0bbe08cc016822302f21f640b4c543008e1c6c0b444318e36063c33e87490632011c47988df21aa0ac44b78863132610c433e80470e36177c2a18233044605e474388c902d31bac37e89e102d21d7a218c04708610b8e38d875705c527b649a88e5119e14e44dcc2511bf912f625e890a8e6325dc0c9870320b22772381c19320e51a2e3c2875b00f6215a2b0c8151555147e2a7818d23a114761c68a9e89d70f9c4ab873112850f9e6288d7111810d1e2eb85608473242c1c689328407011c0368203127508ce2a18fbc84070d1c1a182030d0a302448d420386860d1c013802b031e1c6c48d8c090e8a3b843ab823907ce1c6c1a1818f008e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11bc535cd2d155903566c9854f0dba1b5406a8445023a419a515c4370b5a16ac0c68a2b00520ecc52fd0eb18a128ae023802d212205dc1d6917b00151c6e37284bb1c2d1ade38d8a6b0026362c56381f702e91116222800700521ada484c72721662da2448c2dd137238523eac02b1211123e467893316762392220c3af18a5106e03c87d4865b0bac4f642038e8a297c1018f8a825f22d420d84b9086a10f4220843f1a9a1b7c36b84210da21b6c536858b025e334c1748d970ea242e465a88cf11220054247806f01120cb40f0802d034605342ba8d62825f106c368812f1456140c49c4a2b94da28ac097841b097210d421e86d11216233c47c89391f0222dc12882a514c2344449e8933155317ac5f34a2b91ca22d620d8d4d0dbe0b7c5158aa9002904be20d812f116a005451588e4916b353436f82eb15522392097ca6d0d42106c04f84351a9a04bc21e843f08421b4448588cf11f23e0412882a50e5221ec4408a7310561f743c6877100b2014c5d4853b0eba24cc3d388911dba03f409248358b16231c45588db1a160c7c41a44d384a20a047bf831f15e6134c0bf877309e622d2536c41b0da227645fe89349307176c1c68982945712e421a844105be28aa530c25114070ae425949d993b2106c25c8435087a10fc36886db119e24d445b88f90572280c16f88e504a23e04530893914b61d2c259893c94c30ae44ee8729126621ec2f087d1181a2782501c8cf11f2106c25c86d11aba350c49c893313bb0ae44c78a0310f5276620d8435087a1b4466982e90ea23e0485c8939119e24d445b85b50bc208e449989838c66260a48cc2e71a9a1b444ec84891c2922462f78dcc890f3e04771441b886a10f47c088cf113a242c494872900ae12bc536432d83b60cb47f142bf8dbe1b6c48c42738c6e378a11ec23d112a106c448423d847a0afc15d88ae847b231c16288aa83d314847da4163847a058c2438341086a10f449a8319084227744728277119e1f743e88f8111f2094457589ab169e09cc39480310f1a22043ac877103d127767c08a7c8f0f24d424788ce890f121c21a823d087a3e04467890b11f22274472805716b9123e47288b7126e466c49c41dd9a9a1b5c0ee8d54890f110421f84870a461484022915a890f058c11e86df0dae1d143a4874b090e0a6482782dd091e126e3468f82890f1b5c3a2874b047a058c3a48d4d0316121c346848f83e224d447c89371272448c45b4487887e1b7c1da8ee101263c7c24d41639a9a1b7c36b848719ce36642478fbf005a058c0cc904e82c71b5c2438ce71b32123c0b1874b047a10d421e8441087e1b4436d82ed0f0e17846a189e109124632247c441087e123c291873b22a91e1e7c09077189a1c9443d882b12d1058e36b848719ce10d43a5823d0026353436f86d10db617a483e89d9031a058c2478fc91f7e277412581c5182a007c065830a890f3534243873d0f0e289e7ae83b116111e1e243873d0f0e1cfc22090d5068a0ec404a849a8f0f1b6c38384890b55121e36b8cec847b1b5c3a68a61090e1d3436b8421126a233c4728251170232047b19193047a24dc49c8a27116d121e3a686d70da21e1c2438ef08a4b125424c811b0a4a14ac206861a9b9b152483d427784ee43ec4634dc58bde476c00991bc9b871c8489f4a3f893228fc08d8d2108dd1a7e01480270d3d370645e90b5116527a649b892913d2242a046c08d0015174e2e98916925b247c284892c8be717cc2044b338e3a1d345994dbd846240c471c4a619d1e298419d8ce69913295c64441398a7a205409c85949b7305fc5794529888e14a2124c2490d79097e12f8261001517ce2f98ce89b57150c1ac8b5f0e020eb48754da5888e03da6d1c4150a4d2ff62f491da8123104408d802c8107064c2f38bfd202604647af90391b26153c2d880910106409c00981f502ea071a6c6c2db20ad35fe004854f194909ae39085451a662e7465d826b01530e4400540a786f632ea02ec0a7015200c402e4d7ba3a216bc65290eb1de935c6087810d0541305e0148c169137226c47b8baf11c535b617580130389358e36b86db0c3a103c3114c3d8d1230f26aac6db087e10f45d64d4f8dc62e726a6c441087e002a5d1c7410e862f745d142d585aa299a69ec721067a38aa698c06501f211b2692c4bb05ca019c05e4d17876205dc1644cfd884a24a267dc26b1e0933ce4ff8f0099e3196473f4ced94c24354673ca610e8a402463f4cdf89fe0032030c061001520e6128883899af3b7c8d24cc384b60b4c72480270232067c6ce41d78346075a401c44310052ffe5ff8f850c3d07be29d8cc282c7058c0f7914c914b22942558922974b12645d2849499a300b40ce91a2999f05dc7874c878a963e146434cc99c6e13cc4c24bd5a0aa16cc5ea8a5c8d3716b48e8869a97ab04745ea4ca98ca6255a643c60f0b55320e2358471086a130263dc72118eb3eb430d4c738e3e03342764c7185d212e438b4b3b854e2cea635ccd30972022c36886d30932332424b44738d9a41b2235c46b0da211ca631c54b1afd317e2f3819c98b31b5455286d71726125c042808909be4152628c00720b9313e09e819c986b395c4ff8e5c98631b4c3894c2f8e66084c39b4c2b8dc617bc88c43cd8bb61db43f98b2918620f3260bc02b0695304e65283770b5d) (ReplayFast.packedGroup 6 0x14f429d8d8f0ffe1f743ae845502c700c479741498cb20c7c25288ac8153253c46d8931118623c448285d3122e13cc2e1825116ba0c74723831b1f12014c32d8cd880cb24c446188f1120a245c27991b90a3d010e0548acf00863a9c371863f0c4e15140b1857500ca0c040eb824f1d460d9c0a4415191ee109447941498b6a3e0449c88cf126a239445b88f91216052415384e30a3e196c32e8b7100a60c740a8898883af1c64370843f03ad08a6257890a83af1c643708cfb1a9a3ad40eb40cb800a002475a802d21aa032a0b1c5450e321b8c0b186e11d4e2b3c0218229025e3692114c70106e20d620b1cea702c62b3c02186270a8a1b7c1348ea306b20db41c08229034246047c0890b130a42120d0cc810929058e05480430e323a9c371863f0a8a127c0f880650972058c37089351216068438382291d4609345658e0a849b151438c86e302c61b845678f810c4e09a44d983590c9e0e04396887b0ffe2cfc22788b711ca1b145a142298e322b3c2a2802b0d1e310c380835906de38820d0c63f1d4e019425c83010152190c12685450e321b8c0b186e11eca09a40d0831506861a3c0ef8228862b32048df43018e321d347b1826b1eca31fa135c7190e9a3d8c3a087450d1a0cea054cea70dc6151403288b50f79019602187191d4e2b3c31f862714ae24e40f88f8111f2233c45b81490e4a0ae4327887b0a3e202c18c8df912e1010e02187191b9602a4180843b08721164005826b00ca1c1c572406580161b8c56785450b0a04fc03243018086099e3718f428153010c38c86e31b96151418086e11a6a285c13380a88603010c6e585450dbe10ec21c800b04d60d0463e426b8d1e1a347ae802d0197032c8a54149927222dc72388f880cb1c6431283e1081a082a021c7190dc62b3c6e5854500ca3d5c21a84b5142e291c1c8804300160d1c0a48f85062a1892032cdcb0dc63a9c18089d30976019400a8bd511420304384908f04d610ec21c800b013a04648a54bd581e2372a4e9c91b11ca233c49a88b713a622723b4c76910110c0638c8dcb0ae60c043a287430d1a18443078da3076e045c6508ea30615228603284bb017121e656d88a086031c64371854521aa1a343a0840d0822276c3128ca100160c0443c4bd1930a2152442c88518b6002a5cdc50911c20c7c47a45738dc612d421a8a2d0ae6285a558cab1121d24b632c892c972b1c7c69d8d3500152da637182b2959f2b3c5b4806c959f2b3c49d4b75a1c624f2567c6270e4e21ec433863f1d4e2da45ba8acf12712dd631388c914ae23cc15e8c6718652da66e580d10e3e190c37484371fda13b41ef8b659d462e725afc4230946292a59dc4a308462e547254b1da08a41fa142c6dd053a051c724426184c2256201dc6c709420e94212880910663abc4fc848115061654285803b050a08443cc406f81160b7c00a907516ea01ba570cbd115c12a8612e8b9a947b14e46af91b2925f019427f846c84c3011c497410d80ce0b9425d86e5002a01a45b28d25021a2c7404e82611f2e09fa3dec72112e919be4388394864f16f40bf87bd0fb620cc44381ab064e19bc1fe90ac872710943c68eee866f0ba45dd874d066e1b3436982990e8a1d0c5f184151dc104ae1c98e86817f0ab41288a3c817b022c16f8263002a0a6c05f80bd0af601940954349866e1d0c2d18691069200b254cc25102b633e2536c5e1192228148c486e30bc2150c25d8a991b5632b46bd4a5f8dc63bb2042c0851b2528f60ad89df985a07aa038c0710e46345c89f83af17491b0e00483af16bd1a5e16f808b0d2e1b7c5508d4c8d2f0b7c25c8cc512f60ec434b811d13be1b7436146978d2e28f24efc4b912f60ec4662811d0d86277c132826717a928f682a849317f128ae6658a170a0127b6662833f1a71274600686e50e2a011c38985eb0eaa0034372843709c211a48a0800c8beb10242fa48a9926a340c49e489381aa39a2412c91b1eb645b22b3c4b51431074660781d11605102602380d519690d8e25a86e5145a1c54173875483a314141cd82c881ab3a9c06a41bd9a3e159a06ac5e900da1c6c00980d505ce1b943bd81bd0396053c0e8821b9272173449941d1926e24cc8c78ed2837b01b406a86e506c628f206ac06d0e36035400984b50bd21b9402388931afe27b438581d1037a086c0e8424ba07216c210dc013038a09147f68437003e086c2d68ca50b5e40e41ba87231a5d086e6c98ebf104906f60de8f8f081107466bf801313a207e4125802b0436074445449ed8bd227b4515875491270354036871b02f2064c467827711ca23e402388930fb61f745198c0d13f70c7c0f5489384a23cbc6f889fa84ef09dc44988c505762372515c1c9038e35fc12281748323231c18f88da81ab01b42f486e5008e385438782e7032228ac3aa86810cfe0352515c1910c9e01b437285e90e1e38541738e9d0e3610dc02387550cfe40e45368a2b0b5e297c6524a2b808e10dc59d8505022e2da439484f114553036634872696d321d4508873312792cee0c680d70e46111621b844509de43d482e40b78e4602da515c4690e46421a06ac0d5005906462f4806d14da28ac015819103a23f22536c6e51c2a0b7474e871b0bd2011c01e4a2b80da1b942f48e1505ba0b9c74e871b086e011c51586d50dba153406a834b072a)) (q (ReplayFast.packedGroup 6 0x2c1e38e830a95cb1c8c1854ae394663e043944acb8e3a44fa55fc7410e860d0c64048ab875e3a8a41ac8d311561cbc46b85c310692416482894712b2277446148c584a20c7c6a38726906b231c46988c5237220d255ecd831bb52ac632e91348fdb01243f6471385460a9c7cd8712905b18ac5fd462d871a18b4842882d18c129de2f48a6494bb152c37282630f7a1c846f9868b167a078458c9047005a3eac5fc4883963e220c73f4a5590ea1c9a524c32b209928d64148a330abe1c941c08a54943b175479d48b591ca02f625d86e505be32648778f1d0e2a1d2c2f8801500d2233c47c84bb0dca0b7c38a85b523aa1c9c43d8b3f017a250449f8947216e2c0c45a8a1c817b1c9c43d8b3f09761b9416f87150b6a3cec45d88c3017a3702108c59504221642080c3230201159e3a591bb0e3a0c560f483148a0712d416f82d3147100f637285f10ace140c01e49f7896a294a4f6c631181e397c6c88b02930310ac253898093a7464c0f48e93005926fe8d49112937746a420b49a58dca12ec52d49a385da326a4c6c74b0e3a080c2038ba292fb410c64049739612470c14b854d0b65253e2f381930b6124c681c8a5d0b6124be67486bc925b01b43918437160d242636c8e62810b242424c84950112021466749098db625f46a64775875e0ec45d943378a263bfa199c33309720cdc635406980ce12ec0348dd68cdb1d3c33e8fdc88af115c089800488af0104089800687d729dc3368e26879f0e342e884ad0d8a2b9c571815b02ba055421387750ef20fc41f58457079e015c008415f8bc60372099c13302bd23de3798a351df123c618f8bf08a1f143c78a48e380ae121a470c54b17292336169825b03320a644fb889b8232025a43ccc5d00151c0625d8f24879b176c35541b3858a003c2a1876d079a32bc0d945118a222922037c4b900dd1a5e8e18a4682d3268c0b48ea50cc3151c0054643948e11ba305c2dd150d17d637284bb0e2910a60aa84291b3d000621284cd09960004063802307b1174e02691128b43392c4328a3309f2315459d45759df230143bc8c451ac21cd21f6c3ed1f6226822b9c32317e5147e33083210e69145615e84e3984a25ca26ec6e50da61b4416f86970972022c65b800d13da1262269c25500a609d2214c6c50d9210a2267c6090c16195c32a8d508193032488944b3876a2d32257c59f0332129634586e0843f0b1410f4455894e26fa037c69700dd04ae152812a888709b4484435b855e0d6a21dc6c71b910eee23a887886e30ae428f434780122afa08ac1170229068621f81a0867717d406e430385763992165c0d30b4109a621b892e84cf110c165424d888626320a8cb731d4505361318d3c82931a1c58640db8872133a031c11b21c1002e031800a819f033c00540c98192002a069c0d30015017e02f800a80930124005403f807e002a017c02f0015001e00380da8133001c04c4005800a036a04ac0050129025e0028096813b001404e41278962015c54f40cb87222d9203fc7190056009c293830280771514313863f159e3a9c02180a90196242c09389391f021f642f786e30e4a21ec51987ff0fa2052404f88f92302113c1c08585029e246c49488cf126a2d3c03f85c1007505263ec909d137a1142093c5ef05ce30ac3718715093e0522065cacf0152010c75386271f021b8c2f791db0e4a21ec3ff890b0452227449489bb1c6d02a602185ef1d4e1b8c567863f0a8a02a40658c09096a28e459b8391148e0d8c38c8f571bce0d1a065c0431e92032c054826681973a9c31f8627019624e413b81268197032c24f8043159e18fc1738c2b029324e4494893512362e3c49e4127926a239447c889d12361c9c1ad887a819702a43718dcb142e0e447518d4e8153010c2f78ea70dc6372c3138545087610e400581650b0a116459b8c4705ce02a436f80cb03c21a344d2814d063205e464740a9808617bc3718545087610e400581650b0a116462382e7166e3d2421a8ea7159e18fc313893d024e232c470892311ea0c7c0544127824e142444d88cc824f304426e404394ae18fc6e580430292049c0a88acf0dc6189c2a287550ae63214390826312ea316c21d800b03af3044874412782a22b3c753863f0c4e049c46b88cd11a6342c45588c91d8e21f442990b10a29049e0a8863f0c4e07c40938913121e22c432c8e47184d049e31f801502922b3c0218dcb0c4e3e04392887b0ffe049c04f8057045238dc49441279f021c9444e892910f61ffc37182df03ae325c3aa812716ae03048c0804d1c6d075e43d880b097232144b84151808624f20a4ca5700cb010c49e80430c4e18fc5678ea703e201940a88fd5232e2b4c32c8149115e23740bf901111ea39fc1d28b6c82a342340a88cef11fa231c45788dd04a20a9c6dc4151927242340a888ad1bca23a20a8d1b9015220d446940a98e4e2ebc43a807321c62844282873513ce24b2032c1f1127202a4032815103ae238c46288ad11be3dfc6de41d782a246e40eb8d0b0cb2094445d8ab10965075e0a891b909862ac4269883482a333bc47b8abd098502a60a880a9232e2b4c32c814911e622bc46e8abd1d8e05fc5e0887b07762e9a0a8c191015205448cb4191832223120a8c65915a6052447988af11ba054455e8ec70b860c94128817f054e2d847c48bc110f6) (ReplayFast.packedGroup 6 0x456438d8b631215106e61a8a85093e3a721edc06d16da1c6c12e8263113a233c20d88e48487152c23a872f190a01b45b6871b04ba098c44e88cf07b623920ffc5e90a9611d4397847b0a0a32140368b6d1a36054412181ff03961c6c009447b9cf223941a68be31232152c390888910161f742f48475069a0b9c5f18e15093e2fcc38d889d18f22c941cd84210b5e1e0c0bc88cf055211ea5f9c887146601b44858f810fb21c94551863312652fbe24f854b0e4217a42d585ad073605e40c68d4117de242a48cc2e70bd2446449e8e15093e1a84399864f234e1c84874854b0b5616b41cd817917de242c48c806d12362b8449449198a9617a448c84411b852fbe24f871b096a1a2c44e891b0f06306c4674be391f21dec49c4bd589f232325e1c6db0da2353409e858097831b3c2a78904975f1b6c6094a9985322a641504b9b9902368a5abc4350976331c5ab811101dd2e463a88c9a8dff18fc2a586fe9653152c5504b1385ee18924eccfed13b121b639484f709ea1e02258c4b100ae21b22b4c6e51d5a15a469885008b0b1b8c2a1837b172a1614313814f08852c461cf8a6895f32434279892a95df1c642a286770c391aee2f686ba95a7103489e8586958f07b481b8ac688b31b8c1c884590f7d2b4615c88b6958f156c6b74abb8e463fb426b8dbb1b2a279a54cc2db143528fe2ec8958940f150c4ba4a05889201b24ffc75f0e46444466e84ec93ef179c06e49ed942e007a4eccd2f0a4e13924dbc6dd049e26da4c2c75f01f203d463983df2225241602f846e878b00242a983c491b718bc4f648cd83fa403a3dfccf70dc11ef6399873517362b4a3cdd1710c35032604780c884f709ec5eb46ff8cea2ffc66a46e7870219546bd416f80ce05ba301c54b0f7918066a18ea7176a0bb22ccc4b50dca2ed44fb8a38899f10d425a86e5147e0b221e6c05f08d90f1e39087bd04c6316c34581e1078b18746598622855f18ac12fc31f1e1506ce3a686571d1506b638e802b004e149c37f41599a8220243fe8b1a801f469c023800f0dca1b8c12f40b3920e2f1448e400f8166246c327893917820f0c8d38047035a003c0d988f9055e24dc472862b02b20f1446782e50bea3e044858725178621ec1c082390f7e2aec2a18b91029e16b445b81790462176c15681aa878b18ac327903d04a221ec43e878d0fba202c41f852f0a8218043018e190b56133c1cd859882b324e449b862b17820f0c0d6800f016623e4157849f23021c5438d810d054622dc2ed903d02b221ec43e85431af61efc429817916520f1c1e642af878623e449c81b3234e06b4327800f178240f443d880b11ca227438e82af00f212a423f8dfb15dd06ce05991a7008e246c215892880d3246c4728929119e01a444e41ad8c9e003c5e080b3078606cc25f91811a022b7c8d3804712723e0449b88f9121622dc3158b77178608c42ed887b10fa0e0411c87bf10a61b8c2a183cd0b0a16b41e2814f035912fe4488a7703261b9c25f86dd015e2c420d9c3c30c9e003c5e091a70dca1e4c00986e7016624e449b891b11f2227445b84a90f3606cc43e8c1c8f3722dc372893313ba233c169825b119a2b543458f468f270b7c2fa46e79b1629dc0c982dd158e1b7414c81f71ca11aae3a686571a0e446232bc6cd0e863e743a046558b0a04f41ac448985d217d20acd1a71236011c0ac40b381660f0e680864f166624f21c5c2e9217102ce5e080b30caa003c371864f14be0e2c2208b270ea90e2e36d86d10b56122438a40b39782003c327838b234e011c1e18f8101661b6c2108d4d0b5a04f46328c4d130a2be2059c3c31782003c32780b30caa150c58985ac8cab469c02383c304bf31344b48f8115a102ce8d3804707863e045e0800f0c9e02cc6268ad10ca902ce220825f0dce02ca32ac9690787469c5e0800f0c9e110451683c30daa1b742a1854f0c5200fc8a9800b13ce1cfc5564629886a12d43728ebf08dd0f0e37291a7086a2f04007864f08822b2a1c5c4b905ca0bac5e08d010716236c482875514090e2e47c82e505d6193c5e0800f0882162c49c89d9119e22dc4ee89330dc62c9a03bc57313fe01da0acc929116e24dc49988e5119e10ac3148533153101a621582a904a23af2007cbaf001e24da02ec4a91869003e327800f166634da007c937178217842f48939001e22dc49988f913ba233a007cbc10bc231342f480150caa195c45b893311f214cc007889d00d23e0411c8a06801f17a445b85e1126624a413685b502b213cc27b84f515ba003c162853310f621f4415879b10a63b4c2af805d0d55056600782c5046214cc5038bcb07160e3443d887d110220ac3cd88530ee23b4c3558daf00bb05641e18765133e1e4c4c3812100b901a617280689783271c49c4bb38e3a1bf25d7c047234d186638f86e504c6283c30c4ba791fa23a48cb80be8c331b9421b871f0f7a34d466b91a9029a13b46e7802d21ce1862361c5e10d852e562f08c9e96e721ec3ff890b19fa11425b5c30d13792d563298ea8961b35646d4422b857208ac190866b17dd27ce28787851ac235e213fc5c116ee2dac5aa416f84fe05bc4f9427f8dd22c3413f4b6d8e4601b421b86e50dc1197e32f850d19792d8665d85850afe04f43578b98964f3a8c0594b0d8dba2c9c12f46618a921982584c3910b0d))) (q (q (ReplayFast.packedGroup 6 0x290c8b58733112604b2055c723016e002408780d7004e026408e90670dba011c05c812920d2141449e8a5702be00a421b84bb015634bc278845d01760dfc43a83b7142203548b58733025b06742f28a208157043c03180b7005210dc26a8bd308e2191400e8f2481331c8c01380d7021e02e40948047127a295c0af8063016e00240148437153613bc20b84f109fe2f4c1be8975048602648ea80bb10ea02ac25d812d023e0c6426183110c9e003c2f28c528157475421b846f009a29ea04cc099097602ac5438c310eaa35744304129886e425420b82c88173043c05c815f14ae035c21b8723004e425420b8a9b09e2018c05b84ef06fa25d40139095008e288c5c980730112127c09482b7037f219451980ba825323bc48188d913162ec2087c0b7086e1c8c1ef85511a5e3fb41009148817302dc00480d7004e1c8c05c826301bb0cfc83340b982be295c8ea893b0b96431c61940ab816202ac2374063816e002406b80270e461b4c03180b9065e15ec83340b9808e1b9403186ed0da61b3c05b800902be035c01484370e461d4c26b8319023a043c19f91431536200c20b896b09e2119c22f83e3092a04a406e869f017202ee8ea8724817321d42d980bb01720bbc0df8311233e441a2d9c87b10ce312c410893a8253011c2d985af111616d44fb812923aa2d6a1f1c0b700121b4c376806309ae0cfc1f144d781ae009c3918dbb20ce261418b43e3816e05e4376815f01ae1c8c18c811d1536200c27891d5186d02de06b8723008e3a8c05b83e3153615e42788dbb03b20c644f884d70d9e187432787731279135e06b83e315361c8c2bc8ea31b760cbc05b8313067e046427884371a66444c02688e511f22d7446743e3816e3a8c08e811b0af502de21b87231d4600a405b811d09ae0f8c69744659952254a11dcadd1289057e06b8029086e1c8c232823b02be3a8c6dd8fed0af234bc08d83e30af71c8c06b8dbb2296261400f415f8e46057c5678999238e1a520afc3910a8e0024232823b0dd2035c013872320ce09743228bcf02be15ea322c4371fda11c407a8a57062d119637480d7086e11947f68645201e11c2322c6e9086e1c8c1c88b65210d119637480d7086e1c8c23283911d462d944e58dba88cb1ba421b872301ee035c2328dbb0dba097443b85ef0af7336c7fb4465808e24f437480d7086e0c6408e8a9b0db213c42f085eb202e1914222c311165908ee39180d7023a15e43748437088a08ec36c80dd086e1ba408e872301ae15e4222823b0db2057c237833f065e3a9c08c810f08ca28a4260423b8e46035c08e857902321ba421b84e113960e445678ea30476444a232c723144622ac597444581ae0cfc197811d15361c8c2bc8ea70dd210dc23084650db211140af801505de15ea222c4370dd21c8c06b8a9b08c213fc7a78f2516ca111236cc029179e192c2a380b681931b6436b80c8811f023c88947a38c6218bc3bc44819fa6120202ec07911f20c7c02e476389762272001c9ab0eb1000600187630ff21e8c000487f854a07ac3ee8a888f071e0c49f486193fa24d2407c4cb101e21fc39444a1874a128450047df8b922a0a3dec8d111ce3b3447d8a0311711e0e4698ba711751c5e2e885dd11710a764608945129a43744a94299853a226c14c466f8c4a10345d643db8e9e07a41ed44a599ca248a1f3c6f10df20f9c45f8e6d128511ee23d88b310c2248a23dce4b0dea22c42ec891287b72acc0164377885638221b1c5e922290ce63378cca860b15242a38904851f095c54541ff85420a6c16d8e228367295c0d986e51f3601b41148f810e522dcc4858057113906ce4dc80b30a9617a417581b30b5a05e449e88f91f3607fc3ed8f4511c907fe37286d314661ca45b68f8083671b94371893d0c9e19d449c81b303fe221c519806d0e52263c57c41ff80da1ef20d9c4b90eaa1c5a059c5e90a96011c34381b314ee0ce41ed83630e363e0414782eb036224e40598ea70b563e140a486270e4a21ec3e888f911ca07fc4678b4f1892053c1bb89e0816746043978adf008e3e04059890b2302152c34385ab07361c64182850520ee0d1401691e716250c1611c8158851f0d8c2f4868705d606c449c871b0a960ce453b85ad031a0f6c36886d30dc63e6c8c0872f15be011c7c080b30e5e2b7c0238f810a961a1c2d681790b560e6c38c847b0a0a2394499907704a218cc18c8345005a479c1118625060a2f44026911300e612043ef828e88f711f44048a33121638e45bc892a83631d2c32b81b086c7011c49486870a9629dc47285e90d0e152c2d68339031a0f6c0238719123610ac23d836303fe090a23dc5e906721a1c2a585ad031a0f6c48d889d00f216ac1cd80470e32120440481ff04862b8a1edc54b0d0e41ba1b1c90b0bd21a1c0d988f90672127c74e88cf1f022d744de82eb1c2a1b448c082a9990241e2121c6e5094907fe2a583390bd21b4c36f824f04ba3a8c46781ff127a011c7458687044624a447c85ab088200b4152839b06da0dd448d8345029210ac83b86270a0a1c9c6f0887b009a202c23e8bef08de32aa0ffc25d119e3a8c12786d30bd21cbc0ff891b17fa110444e867506c601b448589bd05523e0453941ff84860b9c0ff42438a9623e412183da8837098c4ce43db91f20f6c4948281063e2a3c44487dd0836) (ReplayFast.packedGroup 6 0x22444e28013097602bc25f873d053d0266023893d01521d5447c85050e4601b403186e5086e051449b80bf04c625d404c86b320721e4c0a881f514120b7485f81470536103c18c84ef09ca0c448d484f110ea151c5e5893283eb141447c80a9008e1d5403686e5028a026405f86b30f2605440319039086e1c8c4ba81f505090546036843700c61c8c50d8fc109de103c496409980da10dc3728723017e25d447c80a9008e1d540a280630132054438387090d6a0a442f285eb08de0a1405e8f1882a302a4023875511f201b43728145017e02640a881f585a6233c45b83bf126d054603680bf0f2602a4023875511f224f43728145013210dc39189750e2a05440a3826482a3098c21b87230a0a054420b8acd09de15e4278846106fa36ec8898319052e16c4222415184c6286c8d4854d1c910266036872304c6018c28285f105ba246485f801302a2286c04c4151886e13bc2bc840303e902fe47c80a9008e1d5403686e5028a10dc39188e502a224d42f28ea7119e094405f89190b0a035205fc8cf01521d542f286e5127a23e445b80bf06f604b205fc31f017e24ca0a8c047127a23e4472831f01521d5403686e5028a24dc21b80630e4614143318e5f110e2a0449985eb01ee0544033825d0dfa026c2a38661137d054647288f9119e192c70d85f505d622da0a2c43700c61c8c2828d1b1fea34cc32081d91362335c0a8861f1d4e46a427883dd119e36ec394802d063221ec0a687dd11ca2bac5ae80730ba502a62828145015224dc5488c8503ee01b2054c1450a0a0abc0548ea7119d02a638288e511f2011c49e831f073a22dc0a280a904da386c0368e5f0dca24d438889a505d91c161ce88b70bfa02a447c90ff0e8a233c38283bf877e2172430c547235239521dfc047127a10dc37288b70a0a246c39182630dc203dc2a18547126a0a548d483a50af20efc5a0485d9266475450e47058a0a1c123a2c50500da1c1664286538e3a2e0a1cec39d008e24f40a28be10bfa02a447c85050e4601b421b86e500c60d3c75588e5063e194c01587050c961cd472f8893126a0dec58e80f704ce26ea382c4370e4617f433f840f0622139443a84f11fda2f245df465391f2239418f802d047e467c32787350c9722243ee845e873b051428282af90ba32120a2c861015223e42828145008e1c8c036893d127210dc372870f09760abc49b8d1b1a66335c278845d0c9624cc6008725126a21ec2a587dd12ea2a8422f42af828a011c49e89390ca601b43728711073a0abc472439d85ba22dc101c32f1c8d05162828c851252080c38e87450e822e0c1a288e5028a1a3449b891b127224d421587050dca1c3c25d889d073a0d6c263887b16ed1c1629c8f8116ee3e2443d8251167e233c8728705116d21862828627127218ac319893712661c84412886119092096371806d086e05445ce40a98b6a23e428280a90bca17ac412885d8e3a1d143a083450d060512412c935126614c42828c8500da07dc49b88a9104907de0318d1b1fea19040ec861f1f5a461a054c91b0b6a141449c81f7126a21746428cb500da1b8c2f78437116e2af449b8b9d0152054242ec91b127207dc49a8505008e1c7449487450e820d140a2868d04ff24dc1d2839d098e09fa418c935127222dc418910083ef14142f485e1116e24cc4ee88cf1f3607dc182cc8504071c7410141f784ba17842f4806d16da10dc44b885d15aa1c3423741c98db61ba418241c7838e07dc0e4496b9e3630ca396cf810e591aae2f286aa908f03ac0a6432782b609441538271108e1f3c31d8326900718cc1188e448d6f332c4018bd6857f17a437282dd057e1ada48cc2eb0be91e6e3728435096a28aa1bac3750f3522ee2a286e30bde02cc05485810afe05941c88ea3048522c637184b9166e00545ab806e9157151405483c6913f386c095873502f2193c11947bf8dc6150c2f583e30f7e227c41081991a2e03748238908913f3a9c3718cdb19c5226e371854500860f1a445c22b0f463584546878490ef0d048d78f390236045c7b448618e821d14346834502891e6e1d5879a90b700ac013852690a3111c86247b98f121ee40c244818d9227d44038480909b430c8b389209043150c50685808dff177c37f4803952a291a14cc851109a2cfc50881d084cb099414c47f985a640923efcf590fa51dce67b91c31c911b665208a468d3f359c26746978e96272420e840703f51a560bf89ab1be20c648db893c8c8b27ac23642e584ba0784121406789760b9403345db917e248c3ef894a8a07176c1c885028bb710d42818b690d2d092632c888282df00ac341824880cf019c0b790250d1516ce34486248af700ac013885a89af00ac3708f4123a1119e59783b71d4511961c88ea288bf227448d88e500f22a120a2c527028a00b21f1c68b086a06645d743b7875e32820b4c1690d150cbe45b85db12710a562e48934821f043c8de4169831a35fa0afccf7052a444a096c54316c1043e2f682cf02d1037655290391f3e00b205cc00f08c902de13180dd005902ae44f84ab1239026617c829a80c71c8c01380d7016e0024087806304ba419c08e83130af1018e0878a5700c602dc004815f01ae009c21b872301720264282811d20d2419c36e80ab025a221c51982ef13fe11a2177c4f1017504b6023893d2382)) (q (ReplayFast.packedGroup 6 0x96a132c44904522274023892908923a9c47188ce84b710942798eef0ffe2dac228422d8a1e30bc4c3421f8d3e1662101cc2903b246a430f814d07ba00b20fbca5d168a38d20cbc21d032d07d61a08e0083d319f453c885b0d2d079e3a585e50cfa195c0d88a5b03ce07d436a89c903d2148c245893083eb2a942d68ab9233e06dc20e41e78e96179433e865714b628ec3a3848b0c410796371871d01ed05f600483ad20fd05b64a983c912ad051642d874881c71c74013834520cd02be2a3843f1765010e0218aaf003214145c0404380860c3400c4043803214140218b811909010e00c804305ce0264372877b081217bc7a4801303863fb421b85051b09010e023893d086e233c3728099126e006428288b70e4602bc58280a71266010c3a88c930baa2c5c4d7887d017613c488885a4814f1b9458285430bc2029a057c8b7119e011c05788e5054e094400c80990dca10dc391893d126e141449a866302fe2bcc18c80e3126603dc09982431d460e441ac814505d21c346284145808e24f42828099126e10dc45b87230dca24d433180af11ca05fc0718933119e09441538af3063203dc09982431d460e441ac85eb127214e44e884bb0b92164c4198a33180e1692099c7230dba2182071c539150216f46df40af8e46011c49e84370dca006428282d9065625d41318a49028e02bc0cf821d061646a41878fed107502be04c80191722150c021893281330064282826b190a24f404c8acf10490266499872f190a0064282806d1a361b9421b81d9013224d460089390ea207da04cc71f0a96370c1ef85b30216136a021c939180224d4319872f190a0064282893701aa22dc391806d086e010c467878f104e26bc4e6887d16aa420c392404385c22c3a00cc0a9013232143a58939003221ec021898f1265010e07180991252010c48d85070a163e0437284f709ea006443d87eb11f202bc45b80a9190a1d2c49c8231119e0ae481e8d5b0e4e0d442a287790c4e1e1418d83c711c9038e00c887b0e4e02bc45b88f90132010c48d8f8100ce227416289290a0e142c27b84f500321fac0548c850e9624e4118862b0c6e24dc3bc83510e3215143c283190636239412d82e50fbd010e53e801981520264642874b127223e405788b7125204cc38c85050086193c3a4831902fa0dc4467814502a2246c283850b126a19743c287a515621ffc11881e502da006451887e9043e0d5444e80e300ce460442a416d83ca08c44cf816d0c6a1f8a0f2c231002e18dc3f1816c82fb026464281330e320514057850502a2010c3278749063224a448d85070a1602a43a58939126a19743c287a5156223e445b823109ea13dc4cf816d0fd228cc6ad416d86a20d5416281248087246c2828099190a02bc099814502a224d449485070a162cfc47c88b701521d2c49c8231008613d427b832f074a165c0be878521261de20a8c5450e32178434388431732402c105819c8087026464280a90e9602bc197816d123605143718099190a04cc38c8b3f10161ffc47c80af116e02a43a589390462010c15182ad058a239444e825b00ce4604485852918062c6c3138381172a24d442f8e48808705b404c891b026605146428b3f0fba23e405788b701521d2c49c82310a3224a4283850b0a8a321438c88b70a0a0c6483b902b0e9224d4021868f02a200b44728bab1b3a330c09e85290ff2116c74d416d813224a448d85070a1605140998b3f0fba1ffc47c80af116e02a4642874b127208c43978505119e0ae41b88729063221f4440907710a61dc449a85c30d520544472816d02fa44ec2cb847711363254485416d8efe0ca20a8cb43063610ec3c44145815e22dc04c80a9190a1d2c49c88f9126604cc38c8505028a193c3a4831910060ab410588e4828b026405788b7015232143a5893911f2173c8c1413381520264642874b127224dc0548099190a1d2c00780af116e23e43158202815f026449480a9190a1d2c0578935026624cc2f7891b12720544467816d028a09fa0a8c0a9013232143a58929127204cc499815110f640f471c87191176242a0a8c8f9015e24d448d8099125210ac09989330bde1ffc3e8815111ca09445a7878d029e14e40a2893682a302a404c8c850e9624a448d8939015e24d42158133126617bc16e8b3702a2003c49b903d0a72273c43a878b039a093c38e834106160a6c0c3c0eb08ad054624f86e30e32151401d857f070211647c08b1b12150516371854500761602099c0af126a069c04c8929015232143a588f90a6204cc49c88cf0c6616dc4c7887b10fa08b4415885310e60fd40aa891b167e10ac285842d0f1a1ee412a83a90b2904ce0578935013224a40548c850e9623e4282891b0856142c28389390266239431985310e4e08b443d878910561e341478385178d04ce2db863304da14c40d38a550f161c9c116887b10fa1e2441588530f6221cc0998a151de502be75385050152026464280af11ca02cc49b874b001e17a42c581a711f224e4467862b207a21ec43e87d10fba20fc1528b4f16a209440a28ea90c0a18240c3853f0a82079c145816100621d6c3d74145829e24dc0548099190a1d2c007892911f20f4c26383d5099214bc299854112661b8c2c08453003e07940b087af0eb600c46d640bf80a601644cb40af8bd21d2c16e90290326) (q (ReplayFast.packedGroup 6 0x3a8a06fc72914de2dc413c86c904a613342658ecb01be0fec14f42e58be224620c1c18306360a1a07ec86f0ee2218c4c980fc85c31a8c55880ff81fe0d42098cef30b261df40988e28858b171c37a40ff81fe0d5a15dc12506ad0ae63478c80801b003445a84bb05be274214fc72910ea1fbc39b8323185e08b43c487a102061334019829e855f29ac322429f94e609540634291927a09b4000829f0c160a4436d86d70dbe242c12184351a96192c8748a42853f0004372890a852324f447c80010c16242c14885050086125c35b807309e22edc4724291800224f4485826d0522222444387dd14661ca427886b708bd0a4647c8aab12790a3e29584971a421912144cda10ef10746419888703a1080e13180630e4610dc3728d331fea186462d8cdf04063fb2139c72104e504860908323149d055643d88890e521c9c0aa84f70f4509fe3908e6a84e707841e24265863e2ef443f804d084211b20aec31f025505562878d810f09048e43d87d11fbe0aec4158b490a6222043b885bb0abe361c57b838502ba05543ad87c702461de212dc8d500ae228a0c7d1e7031d08e61178272806300c414442098c3a3e8c35f41e99196247445989dd11e906ce128831f054a28920d7c2f70c3d03f607e8f3482b31fbc6ba40b397ba0c52052c74b147501be3a5871d10ee194a019c033170901b649a8939116e170c49b800f0c5620c2032c74b0cfa195c5f34001889201b4059806500de1d442248001047224cc13f89291f02109405284b919a631ac6388e751f3623942f288b70e26094449a8fd102b606bc29890bd078230e2052c06f0892000411c8933014a460448d80430366179475c8158816701bc0008933014a019422483010cee1aac0d9406f8892000411c8933014a019449c85cd0c6628144948f8104b624f403783011f3646040d99085016620046ef88b680df02940328939140a24a412d893d0e9a1c647b1826b08923e0400089330c66173411c827f05d2365c88c91811236010c0d985e90692307c343854b101240646a08cd107362142000c06504fe0ba42248001127a01bc3718208814b019413f82e903d21b8c05282098ea233aa052c27f00ca07a400080a483d307a4021891b0892460449b8933047206cc104893912d2209c4178a110ede2c6c7c08047162a24f20d9c449001a24d47c081b2841307a40328751126e24cc2248239230209fc1748c9b1f3601b4299844915e23e0431686cb0baa094445b8e7911c907a649b827f00ca12e40f4893304121d445298e7519a631c446788b706661b342f288e513a624d459a893c841307a48ea844912d226bc43e8209127a011c3964209889201be037893883d309fc25c806505d211246a18c0b000200342f5893d1252096c49c41e796661d3416c86531492299c20a8f66814b24e4224893d00df096c052406588923a9c1328ea700ca24e446788f9089201bc023874b125210942b3891b03d21b8c2f581e723122b446488935053e22dc47283a51022094451e87e10d2a24da0f4c4491d4e019449c806f0ace011c7c0874b126606cc49a85e50cfa195c648832d1266233c47c88b705722394128848f1a2214cc49a89370bca1c640f4412f8dc62aa2037c09f089224f414784b9025e239403784dd0c1504be753812f119e23e418f8251054a112c09589df118a08242ad89351266079e75380651272233c47c86e304fe027c0f3893d051e22c45fe88e5116e0c7c44f428f9d4e233c47c84492302246c0218af100da11244948f81090e2d8c7678ecb00a60c8c18f8321101210043cc8e5c83cf1b8c3a581e714d909fe753844904cb08a444e88cf089201b447189288367246c02187fa80cb23e43508449119e0194499823913ba17344c78633116e21ec41587d104fe25a42af8755196a06cc363832d22fd01962248065051e0296036892880cb23e446786a108920034494842504b6099471c893d10f61f44405829f097222c405287871efe0194148429f808625c2148c7190a8a1b8c46784b9025e1b8475189b722060db48a881a0851f096c49e88f91d4e233c71c887b105609fc37187d10ffe099427984c50a860a3c148812f11621b0c56542918a861784371844923021b9c842428f8a86178437180a523b61cc424f908511ca0e047a68b4e84ff1a84224893312d227745d488b7016624d2132c25b04ca24f212dc4c508923a9c467825b113a08a4471425b9d4e233c39786a104b61d5447c84f3084a112413f8cb5126627745e288b7093e0d8a13fc72f0d421d5447c9189116e298447282df1162297c147425b861a1cbc2798425098a1a8422488cf04b609fc65a8933047217345e2863313063b248c088b70d8e2ff40d989e884ff096c3978425098a1a8422486e3052217bc2f0893504fe12e40978e4d0f0e151401d8b650e420dd429242918dc613cc21284490716460448d827f126a150c5518e7f0c9e328c1cd8ae084b7233c27984250892227412d8229137a2f142288cc912662014313862b0dc617842a187d7172a24dc2c09103029e2cf48a4883902e2106c472428f926a09fe8c08b8f1235000617484490dc6011c3a68d97223224a47c08a5f23021f6448d80430b6a17ac49a8adb074a128449c8809101a0564409883707060e242668ddb027200cc06f800084b7112400689290452) (ReplayFast.packedGroup 6 0x1b84031828500de0c6482681470aaa3f043c980bd067501be02a8047008647545ba400d80aa011c49e845300c61c8c13182dd217e003418c806f0f2628bc00980df20260c4443a8a9d001a114c02a872300c6426485f40df852e286c0e3899480df17bc2f885e9067500367b882dd00aa098c39184530dca10dc37080630502478c1fb829b20ce46a42a38379081243b40068a1a80ab098c02a871d0682037c16e8f7115ae0a6c037808d830e419a037c0550e3a01bc0f3834104c6037c16e829b08a62b5c34591e30dca316c45d804112b602348a98b070026126c3f28b0113d611c423683810e0e072c0a78939126624d431985b703790516645891a81bf114c0a2868b01be01541a081e70e3a1b941318aff01f206646ce87d308ae2c1c10e819f134e419a0a2c0df00aa079c57f8145033303e418b414580aa0d041318d9d02421f4a06fc0550682079c38e826301be05140fa914b03c2126c0758fab0fa605ce71a8272828b114c37280550e3a098c06f8c5b0682079c3458243017231245ce817314d63b0206fc0550e3a0d0422986e504c6037c1218199028a470c1b98cca828b1a2c0a2804114360dcc82d41458e3a2c1c6dd906717d605120ccc0550e3a114c13182430d160d040f386e50fa60a6c16f8a6b055e2f5c238870b06e62e0c3a182cb1b45037e02a871d00de0d0406f8199032a3da407581150009066602a871d00de0d040f3845304c604847958d9d05be29ac0cc8bd7012d06664c8811b041504860a18187160d037e02a871d00de003c0f3834108a61b941318bf90a9e06645828f571e5636747fd852d075a194c09f8709201a160422840b98d161b9425d83cc80ab295c02a407781d203b45eb405580aa01dc65a8077127a015422986e50172037c25a860b214a47544998937126a22dc070c5bd03a1037e8ea8c11003224f445487328173114c37280b9078e154c36d805501be2b0407084bb002604844f584708243114c372872104c6316c0309153003e392412285f1119a072a070c4530dca2b0416e870d0e1617ca06fc4530dca1c841318c5b00ee0e5205cc07708a61b94390826318b6189c614872710ea284405c83950f3502e622986e50e42098c62d893d003243a439b8243019e0c64309830a80ef015422986e51156015422980770eaa2d9c49e892903e224e447c8937126a22dc315882d04920a6448d4077927a015449484530dca17ac3c988a9126e24d403b849f096a006448d8cf3181d01de49a8539127a227447c869d0c1608f446788b704560a5409081550fa22cfc7ef817b07a90156494893d08a61b9413180550bc2150c1f183d71a9e02e406f8ea701c235ec32a83910f7e189c2f08793126e227448d80770952193c651839b0ed2308a070c26308a617841f18d4f0a860cac1eb83b720221efa03bc8f9119e17843c9889d116e150c37280191af6246c0cc8655085612a41c88ecb00ee00bc27a84f708b1037e49e89290eaa003c5168939126e246c19788b711f218ac44140b984c6114c2f083e31a9e24f437282d91722299c1e18d451a8601cc24f8bdb1235015622986e51d4e015473c82d914922e440cc868b0c06029649c918f138501562298263014a179402a872118c6152c0cc824280ab24a449e80b91d4e1c9c43a87ef142221ec3e8882b08a602942f28793057e08f40f480190e66233c49988b711f2227448d893702b636242158e570cd214cc33580df0aca015411680e109ea0da47eb41e988a617943c986e504c610d425a8209055e07a436a90390cfe24242d48ba4841317942298a2f067e0cf4149824b005907a62f28441072a07a20fbc8cf126622dc79d88f883d31e6c22940a59d4e114c372875519320afc05284350c06003c22840a588a63a9c3aa8c99057e24f44948939014a08241c540a58172114c37282630e42269c21a80a483a328d40e840b988a6189c52e91d4814b1a8449484530de207a405281f7017102966088e7e80df0d04052806e88b3222c393887b10ea1f444058a11149635247eb822c816f00a401380b688a700044854451927223e449988cf126e2e3445b444b967e15aa222c0090872090c1b984690e0211c21c5c4c5190a003c49e8e7f21a6425c38d800f127a321486982bf212d0826444882b1385057e6f9861b1f5a0822069c5531e7902d61d48255071500d60458263198a12741d79049196e0a845fc80b502be034c8af4031806a00c221fc6c50aba2a7a217c54f097910b62a38b08883f00ac0ef861f1646187220ec2550ec1106e57a87ae87b71d3c1ed8c810d0a3a321edc74f1d220f6a20bc4f108d23e02125c3b10495103e3d187268803452c08b83f581d60012071c11701c50fbe1b0875687ab0e7c2c843d38832196c35243c190c62844435883707810f26374854312ea178c1f143c18cb214441d28a830b2e14f43dc400b80be002c17943bf9c661ee21d6c263073b061c185412b82560944884438b885e20521c4c0750f090df618e898686eb1bb444243718a7a1d821b1c4a309f20af459d86f707de2b621aac92b008e251a1a8c6f710c6292c2d089a08693353424e4333922a37bc479432d90f621d43ee8a110e6e107a195d1e707c90ca64b38c32862b19d435e430f8b8a2d4a180c6ed16510a7e3748465136d09e62988a6904221ee2126c37b049a))))) (q (q (q (ReplayFast.packedGroup 6 0x114c38d800d11ca17a40b4806f0e9624f448d805d113901be2a185e908a61b9401d87550e3a0dec32440698a0a0c1202dc71d0bca19f453c874b23762e8c4c681fb03621b0420881b70b6101562a5872103be37cc643810a80770004485803b00d21a2c8a5843701861004494842100b6015404c8ea700de09ac49e80bd01722cf205ec62703ad02e649e80990c9e0f442688813194d01be8a580eb02e501a637287211a6601a403780cf2352140437287211a6601a4037803f16ca0e54238406f80d21b9439082fd18b501a637287211a66015401d800d0172316c12e80690c22183c10089f100de0e4400f8a570c9a05d407a89d70cf61abc35886ad08da06943888d6d12a901be372806f08e101a637287210076015405c8c5b1a6602f40a88069019611c2034c069003d032e37280cb0a01054637287211a6600ec02a80b9019602f462d825d1e4a12ec65885510e42188c4f5836f08d1032e0658998817b03d405e40df9be20a2c78488f4817b1b9401d8055017202f41b7901c817b1b94390803b00aa02e462d855116dd022607d8bda80b7015401d86e50e42003421a8d332022016c04480cf017102263728435096a285c2a8839106de0db426791510932125413481a10112105429540b98e4202e202dc05b003d02e675186151b85016e80886e50e4210d469984b50076076402d846917ae02f4034c6dd1d460dbc8a4405b807640440ec872100b636ec75189990a01016e01d843503b21b943908d3305fa01a4280405580aa0bec02d409b92fe27b202dc6e500763804345872104862e740c38ec3096a1b9401d8e0100aa032c39082430a96003462d80df0a5e1a2c5ce88e50136444c43c8aad069a2ccc49e80b901f6232c02d891f123a1a843bd815081f701e43b140b9896a0264494800d093e071c472409b896a0264372803b1c02015406589290e42090c2a5800d093e316c0c380b90a5e00bc3458b9d11ca01cc04d811b01f61d240de830d038f246c4678251026506f649e800d11ca246c215847f026630d4406825705060c7c1929197106e23ec2dd8b10830f472c02a4151864e22ca099c42b1e5211fa06fc2ff00a9032e0ef81d90e42018c68d8fed005a10346e7910b0612283a02ac03b1c021b94390805500d21b746d88ea280d31c8462d91a915c9015601d8e010dca1c8402a8069017b316c01f830a80d301a402a803b1c021a2c37287210dba0974751862506de01be23484bb01ea3c92034c055007603e400f82011c021c8430e8ea714ae1b742a8803f1559015603480f900a901a601d8e010d161b943908471019615b202ac03b1c021a2c3728721003e01546e18d0910e21404238405580761c84700868b0a8a1404372856d08e100ee17c872100aa01a40f083c514ae01a431386e50e4234cc21a81e10aa600247538055063238d403790d50d1a19bc5488b45007622ec0a8406f81322dd2034c6e50e4201a417a8c5a80d3295c3458ea700aa0c64372800d1d462d946e1852f0a9601bc06f80bd068a0f842068a91026613c405c806881bf12d4345806f00aa02f41a18c811f0a1252037c06f0dca1a2c6e1854b0a5e2d947518a571d4e015418c8721001a02f41a280df0e961cfc09984f101720ce403441338a5e04cc8a9805f13ce01a2099c52f0d161b94472911300e618a449c809b097624141c0813311a627544684133976223e206fc0bd00de1c8455f80de82332d7447c40df817a0d140378ea314ae1a2c753800d05ee187c71a89f100c202e404d9112817b295c0068c170dca1a2c6e1852f1d4e015418c80bd00d212d45fb828e817b02e457f819880df1b943458dc30a5e295c7538055063200340378bf7023244dc02f806880df126c70f405594ae1b9439084371a66018c0238319001a305c1a58e1f00aa2b3427683df1b8602e42a58063001a1adc2934055808e24f43728721086e13c47f689b11b86152c4f8872903a621d426a8a110e6e010c25a8da6801b098c22986e500aa011c3918437001a316c4708b9d040632d2006c0550e46114c372826300de0b4c16c82df01be29ac0068dbb1fda2bea006c05504c61c8c22986e5086e1b8405e806f05b20b7c16980df14d618a48ea800d14360a840a391a90a9a2ad40fb40df80de0b4c02a80bd05be098c39184530dca10dc3708047127a018c18c833d005a037c0688d2d0c52010c0c38445072a381206fc047127a04a46e784f10086037a05ec06f00aa098c39184530dca10dc37085430a0602f42a3854923521c8c833885b026502f602a804708a6098c39186e5086e1b842a185470a9246a449e806306320cf4188802d10ea2a746e7406f801a098c02a872308a61b9421b86e100de12d45178897199611bc50b8fed017a0de42ce8ed908221dcc68a83131e9d02f6229805500c643b4164833d111d01be229805504c61c8c37284370dc2003403785490a86151c14289d122a602f438881bd08ba46520dec05508a61b9421b804708e213fc52b8ea70eaa278c1cb8bd8817b151c2a48543050a454c02380430a5e24f421b86e50bd6138468090d308e224dc44484f10f922cfc2ed406f80aa010c131872308a61b9421b86e1008e24f4031806f0a9e15348d480bd06320cf40168dcf030f13c406fcd23017502f6131918520cd01be006805504c61c8c22986e5086e) (ReplayFast.packedGroup 6 0x222459f801500760ad202dc34d1822006600a800d000a00ec0218a42800b005401d800d11ca001400c805b0ace24f48ea8453086a12d402e806311f63a7c86888b9063e0ab42da84c3118a28bc278827b11a1018e00c805b0ace24f400a800d00ba018c0028ea70f05018e00c803b00b6159c49e801500c646c402e8453000a475400690a511ca198c0bf85bd11fe46b451a82ad0fb6221c1468ccd2381018e02e84530076001402d91d50ace24f400c8015214a018c03288ff01c222ba032c05b007600148ea800d0ace24f412f88e480c7016c02e8453096a10d401d800523aa00540068567127a00643c19197098613c475686b680bb114c02d875100b61b94002800d19a6087a02dca570032005401d800d00da23e200cc03b0032003c02d8015000a114c8ea84b5086a42940068939126624d446785b7146a20cc42785690d6e1a942788deb1d91006600284530076475425a86e5001a1dec1728a190ace09dc00c405b88a612d4372801500b61dec17285670521016e2298015000a12d4372805b05ce2eec65a405b800a00ec204800f08a60034472825104da00548ea84b5086a1b9485288f90e4e0a9443e80191bc220fc026846f08da1404079805d072a30241a782eb06da030449b8b93034206ec0e086070e761cfc7dd4041801a47b201ece412115001622986e3086a12d400280090a8e0e4406d8a1708de013401e80671e920d642f58f4900ce13c400a8501008e24f44e882e9008100f600283910dc6151c21a84b5142e11bc79286fd0e46140406d40058dc600540068005007a3714086805b012a00a408d83b50591016e25a8435146d00f600284b5002a003401e8a39148e1b6404a403d800a152401e816703e610d437180f70e46079425a8015001a3d240d1802b004e0ed42958b92807b00f400f4041802a00344728119106900f621a86e3000a005400684b5142e291c36c8d3101290066006893d096a10d447288cf118a23e2002c4b5086a1b8c00c915308da03e400c915316420064720843522a6004c25a86e308da11bc0028ea3002a00ec0068723020a274455d812904863a9c516906106ba08642b781c505d9006625a8435002a28da002c4b5086a1b8c00a8005007e0104321400580ee10d437180f70e46115c002811713cd005600a803b23aa00543138ea70032114c37285430bc22e542c08391119a07f40b88a57104206645eb4015803200ec00688e500c6016c00a800f00ca1c7449e8a570079019652b80630bc2114c3728ea70032029c21a84390d16208402d80150076403202dcea70032114c3918437014d005602d801908a6018c00a85e10a863a9c372800d14ae01c409683911d46019421a84b5165e345c3008ba50eea31642958111114239f2032c45300c6178437280191d4e003452b8071025a0e4402d80150a8635ec2bd8179033a313c41089e50d5e328c1d98029013a019407888a080cb010c04c872680c70034037805b0bca006422986e5007601944948723086e018c5828069011202945178527017a46a449640bd88a60034037805b00ca24a4031803b0dca00642f284370e462c140348089014a28bc29380430bea40e4753854d068e16b42d2817909e2026439240a5801a114c00c8ea700de01a4038843711ca016c49e85e50dca00ec38580a510820d1c021846909e20bbc3de8a9310f622bc47f88c70baa20ac58b40a5801a00640348ea705da114c038870b0dca10dc3918b051d46241475f8b6c81131c8c01584d70dba15348d4876a80e31b944d289a280d3114c03190390e461b9421b8b050bca0064006875100d21b048cf84050fa901a622986e506be2e4202dc66d00b5019603785e51d4e0064229800d11ca24cc46788b704a2056c15380690976122403288f9127a0c7c4ef4069898a01bc4998ea7119e006445b815b001a2394128803b126e14cc2f284530dca110c47c8751176a28b4034849f123603ec099406f80763a9c00c80a4807b24dc49c88f9116e0cbc315831f18762c7a00ccea70bd2114c38d86e500760064173877b1d1628bc70a893d002605a401e85430b36070c037872316da09344ec406f8076003c494891b093e003404488e4807b114c37280190bd20b9c517800d1d1624f401d877b001e385424f88e501aa24a4044891a8033006403784530bd228b425a84350dca00343aa803d0a862a940388e97158200b41c8837b02d602e40c6816520c641ca05cc061019101be22985e9003228b421a871b001a09dc01d88e500b601bc8ea872710f61f444678c1900bb12d421a86e50d3e11ba00cc03b0032035405c401988a61c6c00688e50bd21b9402e870f0032127c13b80bd00b624f406588cf001a016c49e801908a61c6c472825101be222454788f881bf1f7440580df02f241cc5c490390736018c61189288197232c47a8e13113102f622985e9003205a438d803b001a032c05e893c8197114c372803b0e3a0dec8068b94817b192c8b5405d88a600ec02e80470e4610dc03180d50eaa0dec2a18e9716da099c751405d80ba02e6467800d11ca114c38d803b1252475439380bd02f221ec40580190bd2094448d842b0f1a14bc2d7839b0172121205ec03b001a23948ea872710f609dc46787dd1e5e02e68ac891a813321ec3ee800d04ee239449e832d01be09440c8405d9252)) (q (ReplayFast.packedGroup 6 0x3cac151806702961b840e68065014a0b44022820b0c9e00a40168093013a111a014c0290d06025c6268435015902960008263008e0d0401f871d011a048479580a706c20a8c033814b0dc2025421081cd027e07540398065155a06641798087011602c486b8447168e3fec41180a510c6082c403850512ce11fa053c00104c6011c1a0803f0e3a02340908f2b0546019c0a586e1012a073409f81d500e60194494811308ae03b486b879d01d23fec75380a50416396c2828c81008a101c22382d701621d5c235816f070216d4053882312ce401443188071915029e00090a8814b0004032864f0d0631340b680a1a14a208c432883d0c0e22f44a08b0b11a902561a083f705b60114329820b0c9e0a8c131804702422b0c38e80670296073409f8065012a024c2238099013b40148ea8c33015612ac7fe88a2813300044a98ffd12890256000824121ad00fe02e803e80e31fb4075800680bb098c1a0829b0542064c151806523aa1c9c43d886700d2012610786f4807f098c1a082a100ca1c74023803f0c8e01240a1805d0616045c10586af0ca50126032803f0c8e1e7413183410542067c3368cc0807f0004131834105360a8c15080650e3a0124370814720ce067c2cf854d0b4e0b2c01f820b005a32042038071189a00ec166901b2146312c03483e700ef219441489c280e319b449740498002098c1a0829b05460a840bc80650e3a011c024819f028601be02e830b022e082c327806f12a625144a688c1047616f443d882b162e2fd2037d0a510463fc443588370b2624d2024c26306821c745fc90671a9a1a2c024857700020d045fc826300ca011c00e800701c6082c33e84eb1f0217ea032c26306820194150871d00de050c10e82ff20cd01be037806500e201dc131834105360a842d18e5b06c200ea03bc00100ca01bc131834100e206e42fc4071800201bc13183410e3a0c2c075806505360a8c1508179008e01c4241819305b60b540c581150076001c016864f082a104c024849d1896000449d86f710ca21ac519883700ee25444a5830f124501de60e85d7109a2522038c06f04c60d0438e830b00ca0a840388077012a0454770852704150256000826306820194150807700de0a6c5fc819b005a038c1f7865280ef0d04131871d008e00a4015805d033e1a442a18177041501c613183410e3a0c2c150804700ee0174038802b1b32067a03bc2630e3a045406c89b280e30004131834105361c741f78db480df098c1a0871d061603ac03282a1008e278c0378071012a01dc640800917f201747278029178637fa04ac71d07b6019403780eb13c6030c131834105360a84023802b004e065411282170336001c6a6820b0a0a1bec2da83b50932127c7538001008e24a41798b4d1f021ca45c3887502b22452038c26306820a840388077044a022642d820a80e3000413183410e3a0c2c1508047001215245fc813d00ba00a408b83b91c9e160c2c083810da21ba44d4807080ef1c740cf867d0282082c2089069005901be00080eb13c6098c1a0829b05421c74023848303260b3c0dc82db05aa062c0da8583070201bc62580710d161ba426082ae80e3011c3978f8115be1ca443d87ff089e242a037cc811a9a082c24e868314fd01961a082630e3a011c1ce800100ca0d04131871d008e01bc0158221043a08541058e5b1e562e7c038885b238602bc24884930116151c4ba82f307ca17b41bf857d0df501c60008263008e1c741a0806500de088472d821d173e1d5a037d06703c6007422b40658682098c38e804700ce076c03240679f560172032c1cd0002098c023834102423cac032820b0ca6019c049802d0d060fba033c0650416019c036c263008e0d040908f2b054601a437b886510c628cc41e88071236193c03980471252322c49b8729098e183430485390c5624d433e893880d3000449d40678002431a032c00104c6011c1a081211e560a8c0398505190224ec031c0471252259c37b8863100e051202ec3f50615016e3748f568087160c2bf86eb19b5010667a907e807700044d6401980021d5c73740158ece212a007c1df067a1f02006c13904f1001602389288003295c47c8453000a246c01d80010aae003c8ea80190dca0054531800d11ca01042dd83a5008624f418f8b41126d010e2f8800500860034472804712522f9c2158727093e21d42408b30808300ec0008019002a003447285bb074a01040238929085624dc02d88331fa229a202dc5bb0aae475453188291466357c5e68af7017622dc12c838509ee054a020c019000200ec2ab834d001a27f2007c0051236000400c803b0082003c2ab8727089621ea020c0010aae00ec6264019802a24d2000c015126a24cc00c8005069a000449e874b0152114c0238929002a003401d88e5025e127c25d801300b610ac1dd88090082043c49b8f171abd010609784bb0dca1d2c2f580410e21016e002891a8033001448d8001127a011c4948453126600ec00a800d11ca00647a48013237a24e421585c1074a233c1288f75126d006600a803b001a01b2000c00d11ca0c7c1a680011ad200644448887111a1f443ee8a330ee2114c02d88cf04a21ca41528e1b1d0e2d3c718812b09e202840c08a8902c2099420d8d1c80b7003401d805b23aa00542298067002646f41a6800d0032) (ReplayFast.packedGroup 6 0x246c4fc88cf008e24a42158a330e321cbc2fe84f709ea24cc6d085b90a62367c069877d0ef200bc3b08845007d01ae37b8afd057a234202acea700ba003c4b38def119d00fe1d3803f0ae100863b08e7b02f60084339400f9d4e00040078069007201741a680290d42172c02a88650dea171401c893480ab00041a685cb11ca24d4023892914661c9c3e7872f0bfa1ca427b84f51266233c31d8e8904a221b43be88490b721bd4431899310d620dc40a8183020606042c48be507fe19ca007c0550cee082c0078c8080ab018c33b8719008e107c38c867719021d24031805521aa06bc031805d069a19dc20186bd03f205ba02ac039005200042fb403980c619dc38c804701a637cc01c89b3190233d402a820b18be343201cc06912ce1c64031867701a6152c6f9814907a200a4023892900ce16d42f386f310ca218c5198813100e3594686819d04c6082c3938505170e3e0448d84f709ea24cc1ba842b1916233c31d84d1007235246cf899680cf063c2d540639852189c02e80290cee1c64023806900ce26cc05980630d6a0154036807321aa00b40358e0103be1b742a880cf061501ce000849f0a42319c21a8b93092e315c78383ab13b63902035c49f0cee26cc38c804721aa00b40ee874903be3dbc337862506de2b0463340558a960152033c0691852189c02e80290e32259c03386dd0aa615442a58613019e0c2c1a0806c80cf01a44b3862700ba00a4033806b00db266c4b788e715fa23a2035c06912ce189c0148677008e24a42fe826304160d0472d807f0a0a1ad4035872710f6202c43386f705460a6c0398c8b123a2bf454b406b8682098c048807680cf01a44b3862700ba19dc38c8047125206b403385ab190e0e6c4ed806b21aa00b43a4811b0a0a01b413180779df60a6a036c967069a01b439580719842246a036c00112ce3e0448d868b085611f418087ad0b9629c2035c677008e06b40338c8713b616ac1cd806912ce30a4313805d069a1c6449484110446082c75180cf00d63e0448d868b06ea0184472911312c601cc1bb406b92ce1c9443d886712de2392033c6770e32179c35a8e5b0e822e8c3a1811d081a276c668405580aa2a9401640638416211c640405d9e6223e201fc2110ce500a638c85450cee18fc30d83d1008e24a43978069007e259c069806300ba00a436986e90dd62b7c7c080670e921414206852d09963e1440b814110ce07fc4b286f680cf00040238f8112ce24a41a088cf12ca3b44199402980520bdc33b863f0e32034c2a280671a7e161c2f68ea719b5019e38c86770c7e151430d8047227a103481540638cee18fc38c80d30a8a186c02383310e9e1aec186843108e6336c569405d800219dc31f871901a61514684803f00d2186c02e80630d16130404d8b6480c71c6433b85450c7e186c034803f00ba00a44da8719008e3e04397803f15be01a44b385450cee18fc30d83d11252141420684cb227a205c69f886716fd01764b383d1008e24a439786e90dd62b7c7c0805d0a0a203a02ec001008e3e04494820b056e233c4328ecf066501260238929123610ac56d8934807f19dc38c8029136a00a40ef8c80805318fc5774007800200a413180470682001c38e803f011a048479582a300ca0124626806900c63cb402e90a280c700041a08007007e012401d80670d32105403140678002408408d80638eae194a02ec0011e5a13ac03b86f48053098c0238341000e1c7401f808d02423cac13e8028807f011c38e800706820eb4110820b10b60004023871d000e0d041d6821d1e560a8c0ed81cd007e01940248c4d04c641443ab8f2d061a01a485189c701410126000800700521b3c03283410e3a011c02e80490dda3e0403183ad043a3cac035893a80c70d04131871d008e0234090827d1e55012600080290d9e001c032834104c61c740238049011a019c0e680630d0600b40438093189601b2031c00104c6011c1a080070e3a019401486cf009202340908f2b0546475402e80730416141408d8c8123b2025c031887b05b625144a688c111b220ac5a440498002475402e86a106821c74023803f0d0a0eb43a7820b043a476442d8f2b10f6022c1518867009225144a688d91206048c453405d8682098c38e80470cfa082c08d897d10b6149c04681212345001e032834104c60a8414d82a3000e066c034805d0cfa082c640806f92ce19e202ec001000e098c1a082a100d2064c14d82a300ca13ac80340078002098c1a0829b05460a840bc80650e3a011c0038143031601ba003c00704c60d04150805d033d01160008b3f10ce1bd4434400780020194131834105360a84014871d008e00ac013803f0906089410e820b06160d8413e80eb05e61bbc00384b310b500a6032834104c61c740238029004e01141508195043a066c038830a808b00a4032834104c61c7402383ad043a08840ed8f2b04160a8c02291c320a235344ba848d06e601a420b80bb10f6219c024406b85460b3c0df8822808b00a4023871d06820eb41108088807f009c015834104c61c740238e5b1b6a08841d64029807e00a472d865302362e6a014c00104c61c741a0803f008e0234033814b0dc202540e6812100ca00a44a286a711820264393864f10f6082c4158c810a5a468c14e913300d500a61318047068200fc38e808d0242))) (q (q (ReplayFast.packedGroup 6 0xc5200ac807142210ac2848e7f14960cdc6178014806700cc499403f900e2844253842b007e05c472b4033927a00cc02ec7171c8500ce4678a570e2e18e431d858b0dea2194431886f10ce28cc3e7881314221dc47338781133e1de43e587a70f3e01740f5850f11e20c64190898707e6143465e83fb006622b411a8263024a027c6c48089018e052c268842b116500ce0ad8b2b04e200cc36484d080bb22bc31d86f510ca28cc73386390f021f2c3dd8863142221ac3b687cf02b62fa40ad8207046e06ac0898188807f284401f8d611cfd00fe4038a11094e10ac72b8e7f066e0e841098014801f01a4041800f119224344898515184d003e041805d14ae00fc468894311f6029c06d800f127e2d6437a84f909e613ec432886b10c6219c00283551466214c41b8a1103d623c481f8ee5047231144cf83eb14b20ff43db853d1b66061206dc94301b60d540a8c4f316f9036e4a185d711f62d6437a84f909e621944318867146628440f588f123b2356c62288e70c061444074891c807f020c52b803f0436029c256818e807f020c01f88d70c66266c63b4083810601a2043ca57014d020e485893302ea029c0a882a3119e021c04182c301b6393444e40838346004c0c98083066a36320bac93318ce233c0ba818f8dee21943fe87cf146636840ca86c7031d06560d686f6831f1b1429b853517aa065202cc4fb00b104162898eb1154d039e5ac80e71e6d03460688c290209049e16184ad0de621943e788f71672049c2b0838304a609543ad881b1865045625184230ac2095412982ab1fce219405a87991c0d036e107895d01b614c410786f311ee219443588290ffa1fcc0cc83cf1b3d036e48f8423071a3f9c47b80db022a219427c80531466063c6f68288835b21942148198834b14c41f583ec83331bcc4328a331b4220a447b838f0ef2109c2b08255070e066457341a3848e179c56441a1926a357c49b419f811a1bda0cec0e901e603d607a810b01ae00b20cdc4ad122506661378a9e832f07bc1b88814832b02fc13a8559087d064616382c4831f20a43fe8815077a27ba0b7c1a70071005600a867082db150c2f187031426089c0a240d98a8a05b43438067136602c421a80d90081032e2f1816f017a0dea057c0cb02220eda033c5450d0e18740a480671aca178c6868859032e02bc67b84ae8317102c83f417392ce287c0b9418784a610720bec9671e02246a091c23f233d036606c897d024633dc3a483af20a612720bbc26301b105d62e88932820b041406b8ff482e739fc48d406782921a1c033417182123bf2086c31b06f903d607a810c820b03440b88c6f020905c606f80f10aa2186a0b7c543171505b638e81df0d1e18720b5c1031ad61d820b4c589073e165a0a9c54b0d12054a0b3c0850eea125a03ec07d00f62622028c785131201443bc41598d260d920a9c0f50c35054652b809c810f09b41608086829746145dc829a81bb150c2ef80dc800333dc00090f2828f2d348ba8cc681b3048c06c40a186a602820a2c1930d35016602c8a72828715245ef413f8dd2151c1c8857e827b10d465f412f825e042a09cc0e312e904ce0829112825f038c3748d2d08e20e441598104825b03a401a808b224203ce07c80f3005904ae081877c8253175c2ee88be82473d74348897d0762289c4b9834881b325f46cc87491f7e0364016412180ee18ac035411d8a720814844411b8a721994505411990c614ec40389f508a9045e00691d8822b174428e411384a63daa065c691019503262a680c8803b007413f4111898a0f92087c4c507c104362728928821713a44944105a35224a207dc4ff12510336066892881a3034449440d781ae24a207cc51b125103d61ee892881e7145c49440f187be24a2076c75f125103a621e892881c710dc49440e18e4624a206fc71f1251000e3638002805700ac55c40978e32025a06dc4ad172d03562f6816a81a717041e940cb805605f2064c6db1781030e2e183a281830af479b40bd886a05a205dc2a516a102ce2a58c3c81631c8406940af8dd210b2056c67d046502ae38e8abe8097003449e403f809600fa054c4d900d1021e6448086810740e404140a7919e0af447c40a589ce24a2050c4ef1251020e2f38193129e41cc53283790dba020a005c5470a92470a000c0010015027600085ca813700046414099800205b204bc00108c502560008a28811b000462b408980020bca043c001118101fe000890280ef00044a9407380020bc2036c00111dd01ae000895680c700043a9405d80021bba02ac0010ead01260008924808f000448a403f8002236201cc0010bf100a6000894c804300044a2400f80022582006c0290072003c0068069008e3e04000895f12663b5449a400d8072003c02e80290e32011c494872f0bfa1a8401f800906ce1544034896700aa246c21584f709ea24cc49a85b90a622bf42b0886510d6218c127882914661db441b880713f2003445b82c71a4e21b43be8849004209541ba88ce801b00a401c800f00d2259c0238933125224d457e886310d620dc43285b9123610ac2988561034e011c49489351236201c4fc85310856012428583a50902003202ac933126a259c76a403f800224ec7538047125200a402e8039001e24d403186770d42259c035886510d6218c41b880700aa) (ReplayFast.packedGroup 6 0x340028449000e004c49b808d0dee21944358863106e264c49a8a3311ca09443938e670f4618bc31885c5006e199c05981810b120a2c3328388802700f452b8033000200340038073086a1ba446780050bda004c49b808d0dee2194435886314661f3c41b89930e4e399c472871d0c4e0b8c12880f7027e46d4017814f169e225447e853903de1d840c0813b050e0a2c2ff820d00ea17140b4403d80c20004467800d000a00f404288e504a224d429c808e807b00f4030809f14ae0004467800d000a112449b8935006f17148cc886514661f3c3938e6711ca09441718d5f0f22040c01b80bb1a5222ba01ec93500c20004467800d000a00f4042853911ca0944047c3931215021684d8ed1122100f601985ed0dd210d425b8097072234c401e40638b8a2602030c001001a001a021c4f3096100fe2a18a6512ee0b6c5f68c4080570cfc73b401b8bbe150c6bb8042802b1bdc6f78c3310c613dc00a803f0f45005e49389170946002e2798dee800301a452b88cf11f2006c000890b09e6319c6f740018036233c52b88f9127a000401986e9001622dc00b85dd1afa24dc5ac886510c608ac27b8a33142227cc207400b8066000400d8a5711f224f446780630016259c0b986f70c9e219c38180928017177c05e86e90a860354552800b0056044401683b71d462cbc05c818d028605948648627060e1c9c6198a131466127c0d988e48037233c52b88f9127a0004019801b18ce242c37b8def18662194431886f10ce13ec3e78a110ee2024c0f581010642018448d8af116be0d443c2896b0f4a206c092401b927a295c031800100661ba4071801b116e35f40708867140e024a00dc0330dd2150c06a801b12ce1bdc07088670792024a00dc0fb01c600cc2ef8543154a00ac00d406181d2177c2a1806101ba03e407080d7016e0024050401b81e600b406680e10215005e37f885919c10006034893d14ae021400080330aae1a844858935119e23e445b8191002e171c5ac886510d6218c43788e509f213ec2798a330f9e20dc50887710e4e3b9408088db126e006c0308157161a246c18183eb022901860688060810b01a449e81a70002295c49a88cf121623e463386f71bde30cc432886b10c621bc43384f909f628cc41e883714221dc40498bf111e23b940808319010a22a449b8d050a72355c3d185751b221ed41fc8a510c1a04dc0c240859216233c47c8def09e6038437b8863100e21943e78a3309f613e42788c330066155c35085fd01a2006c8a5814d00c22c340f680ed01ea246c5788dfd09a6141423e825307510186070814d187e0672000c00100d1005e0bf815c801717b431f813f00c1000649e8a57010a112401985570d4200044b386f710ca21ac4318837142224d4467891b11f222dc7728573002e171c29c8663160605ec05a4001810a295c01986e9086a24d447c88b70322218c4338a1101263b94131800102aa2e7449b400184c610d437480e112ea03dc2a3800b000204ca042c8cf127a02144b386f710de1dc4431886b106e21943e7886714ae00cc0498a1101510216467893d14ae02ac2b1809280c33a8c21a85ed0dd2151431f8721010a03540a18ff5019e018404740c790ce024a055c93d006617b452b80c70dee21bc3b88863142221ac41b88650f9e02a614081a704c602ac49a88a91a0a02a449b88f90e6a430c084811b023a0efa063c435093e02344bd814706da025a055c5ed0dd218fc5ce81430d1500f62f689e301aa050c01e4097886a1ba425b81c9142e4792027cf650156435415c809680670094034401794661ca439383f110261f3c431886f10ce2844403877117e239842b98ee5130e1e143fb8819103a1e9431e80171e3607b427e8125009e12ac1b54025926600cc49a85b9004a2e8449c4025804a00342dc8c6d0de900960198cb5006624d452b893d119e1a8406385b90dea21943e788f916b2354c01240c78b721bd44328a331b42218c508886b106e219c0d288f906462fc2012c5b90dea218c508886b106e21945198da110de1dc408085b90a620fac79381a5004a1f2c1cc8b5881671f3c6af8ae9025500ce49984e3018e02cc2da821b0066003c33e8117085e21ec34588670dee127c4b38441011a0aa474b83950191031e38b80b380661bd44328a33022e24e2019c0331265017606f854b032625d402e80b3207600b419e8f6e80970384025403380661a8410d8ba080df18d427a8b5a806700cc49c404b82a63d42019c04b14ae00cc00785e700c60384037854b0cea02143138c2901f60ca4015819c810b31d435c406f801e179c07191d500de30cc24f808d010a059c1d880f30d02048a049c8f913f62392041ca11063e2a3c39a8a4d020e11e43cb405d84c6035c04980f9067e35c408f404b94ae00cc02e804b1285017652b8033119e003c224805d156e22fc48086f502b645844328b590c7618e43e78d2b103d017652b80330097018c02e862723aa152c06f867502bd00ce499803312b2012c7398c0c806739c4019886510c6219c5198a11100e020c06385e700c61c9c8ec86270a9619d463d86b8818f368473389010e4e07ac2878f910c4e18e418c83211faa37cc4cf8c41130e064c13182db07e61434150802d0e66024c1ff8923114a308a041c0331272091c2f3886514661c9c31391d5193a)) (q (ReplayFast.packedGroup 6 0x260048a57014e0094000800f0251002600980e9000629d452b80a7004a150c37a886514661f3c393862700be307413180e1001e25d400480890056012c488825b114603045a586c7024d004e0018a57014e00cc0124011803202c40c590d4801f03a40028003000201740b6400981d200d4096833d01e5000e0008a57001200144678013013a007403f806b005201b41288011001e011c2ab8e3909e60e4c02c887b10fa22045ae8b710a7614f43ee88530ee2014c02b816b0eb61d743d487af003e000c2e1858d0eb23cbc6e38aec800714f401181610006008472340239bea3bcc010c65b0219007e31a8637017d004600e8029000201ac2e08009119e004c00e806d04a200a4000806b14ae01fc04e8005003e0124215802300421ba4022887b10fa1f443ee87f1167e1e344298b4f0176060c70c852f0a7614f41d2835b0022034c3c4807d0f6210ec79781610b1e3bca008c14f004200a403586270c6a18dc2c3805500a20e043d980c308321ddc00883ca808b007400488cf0026295c03f800100d600a40368251000a007c024842b00460084374809d1ab61c9c3948e670c4e048431a85450efa1de43d883a5008a14ec29e876100f601545a787cd1326201c6d68507090901560a7816102de1602022c78d1a261fac03040238a62374200fc009119e004c00e806d04a200a4000806b14ae01fc04e8005009e048403b80990e4e14e4328887b0f1a300c59f8045086608bc2c48db702d61f1200ec05514ae004c04e8009000a000400e80711295007600488cf0046015452b8013013a00942ab8005003a16fc7f4806f16b22194435886310de13cc27b8a330f9e214c41b89930ee2237c6ad8727169e02ec128806100c607bc68c817f02c500760118055003e11d400488cf0026295c04e80050002244c4768e3909e60074128887b16b22d741c987dd00a614ec29e858d0eba0a1c7978795063a020202ac93500be0024467802314ae004c04e80250aae00142df8fe900de2d64432886b10de13dc51987cf10a620dc3b88d5b0e4e267c3be80610f4e015402d81ef04e2018c1188d1906ae03fc7ef812480c72b1c098405b8d8e09440c38cff0b21015652b8013013a009400488cf0046017c7f488650f9e28cc3938627053e21bc3b885bf16b200140378d5b00c23074435883710a613dc38e8557009e016c475852f17d22914098402394ae23f40008901002623742df809d12f2219441e8009119e21ac41b8a331ab60944073800500de1de43e1805511fe013c01140558ca218ac85d86670b12073a011c009119e295c00089010026027447e88dd04a2001401188f4809f295c0008055009d00ee52b80010075004e0098068803f00040048005119e002c3978adf14ae029c2df8fe900de2d64432886b10de13cc27b8a330f9e204c41b8771120e356c3938c1d133e1de43be80610f4e1fd42b88187102a09c40cb8ac71fbe007c11882ba8017244c252800a802700240098a57014e0014031806500e30544487406580c600240098a57014e00142df8b5909e6242a031c0090026295c05380050002244c27989c116b1004e52b8009014e0094006c263000e1c741a080050dd2316c009868b03ea452c34680eb021e0032030ce8105c203944cf404392d607b43c283031db500260348a570012000449e80a7138200e606386f4801324f401c8043119e000401c893d14ae029c4b386f710c628440048025123624d449c88f919e225b46f780e301c21414278812e8073002401c893d126a233c1148a57014e1bdc4318a1110d620dc4328a3310ce017c3938d5b0b7e18d447c890b113a35cc6cd86c707d500e6004800114ae029c012819f10ca28cc00d912a80130a0449e80090072010e02f8a57014e259c37b886310ca28cc433891b0e4e356c75b863511f2366c4854039919e112452b80a70002259c37b886f0ee2218c403886b10a62194519893d00be01846ad893511f211340be82311b6637bc8bb83e88013010c52b80a7127a002452b80a70002270437a886510d6214c5198867116e1c9c02f86350c6e23e4226890b1b6610646cd4009804a331c5a68411096e1ba40458147211629fc004803880870a040d3804300c324f402f80011382246c49a8a57014e259c37b88631422041447c851f0781017e00089388087295c0538001127a270437a88631422098c7f08319219d00e60008039197500be2f180bd0dd200bc070859b08cd00f638e8176806f1ba4490871901b100ce07085430dd204e2017c0e90dd22d9407883b6805b37cc0ce40278cbe01bc4d040238b7e129c03181190df1007e21580230a1603141ec84d0803b1094021401b84c61ba421a8b9c80273d0c003400d803a007a000c069010e01a400088cf001a00cc009867d015a05040bc839b0036259c37b8863100e264c00280650e3a2394128828706321d2428280708037004c013808d0dee219451980330bbe000433e84410a862a940a087270e3a40cc751862709be00b402d81590035009e0098a57000200340028007004e319c01740278066000433e81410bbe1dd422086e9086a12dc154802702b22b14077805f0129004e00088cf001a0014019801312ce1bdc432806511ca094448d842b0341004e01e8001000a004c114802f8dee2194767890a802700f452b8001119e) (q (ReplayFast.packedGroup 5 0xc37a8b5910ca28cc3938c1d0c4e005400284f312221a1c0a48df30021002e0058260801f003c2eb800d001e000c004800714ae029c01286f516b221945198727183a189c009800509e624443438df3016226cc02040138c4e13c40018001122e43e427987210059003e0048a57014e0004489800f12b200140cd8ed08013004c2eb80150e3a000c00280130012295c05380250dd2001c53a80010dea2d64037886510c621bc27b8a33100e1dc43938d5b183a189c3b2899f006e006406587ab085622f489282311972129c12880fd06ae0434092807910ad0056006893c802700340048a57014e00943748003000e29d4000895911da248c00282510856129c37b8def1866219443180fd09ea13dc3138a330f9e20544c9880700322d3c586813512a214fc158400d801e175c0038a57014e00e2004ca57014e00943748007000610d40048013001a24f2009c04f015e2c9a006c009001a175c007c72f000e29d452b80a7004a155c001858b00023f5447681eb04a22ef40ae87d10fba219c71981a915d600c437b87e70146020a006c72f000e29d452b80a700021bd400988671faa07aa004c43514ae029c01286e900060004070802f165e04a41278ea316b23cdc1c884f1009a04f404d400794ea000c004800f001a005400b8341000e1a1c01d400d801e00240018a57014e009400086e9002a098c0068927094e30cc31390f90e42180c62d868b167a2c6408740198e32019a00ac009002a175c0094015801e002453a8a57014e000c2c580011246129c00a400f8012295c05380250006000400d8019001e000c5ac84f3007a245a00dca57014e009400c801d003621945bd401b800228cc393800d003643e200ec01914ae029c0128001001a256200cca57014e009400180090002017c007801394ea295c05386f516b22194431886f09ee28cc50887711ab6040428f8026801f04a4381897717da284a004c001000a006400f8009147e230a004ca57014e00040098009003e11ec4338863003229d400785d9003a22cc251836316be343c6cd401f81c2098c00c85b500260024002800314ea295c05380250a860004381819312ee00fc5f682a1213a2a646f7830b09e21ce40a280910c2e029200ec0131215003e53a8a57014e00044898923094a392c1b18def18662194431886f10ce13ec3e78a1116be1dc40f58101001d00660098009000a24f40028a57014e1bd44328a3314ea00646ad8b590e4e0fc443188671216366c5af891a8033000452b8a75014e2d6437a886514661c9c1f887cf10de1dc44318a1110ce25644898923094a2d7c0f5810109f6003e6cd83210085) (ReplayFast.packedGroup 1 0x3a9c03488cf000229d4004800f001a002c2eb800114ea0024007800d0016001c52b80a7004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398580 : (runProg 6 (evenMask 217) (s2398580,get4 s2398580 0) p2398580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h36 h48 h58 h59 h61 h62 h64 h93 h94 h100 h102 h112 h123 h126
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3712,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u94 (R u70 Z1103 70) 94),(R u7 Z1978 7),Z2712⟩,⟨⟨(R Z496 u3 3),Z3879,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1322,(R Z2194 u59 59),Z2839⟩,⟨⟨(R u7 Z695 7),Z4098,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u93 Z1465 93),(R (R (R Z2379 u102 102) u112 112) u126 126),Z3091⟩,⟨Z913,Z1693,Z2589,Z3378⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3756,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1152 71),Z2064,Z2750⟩,⟨⟨Z528,Z4026,Z528,Z528⟩,(R Z1374 u123 123),(R u36 Z2225 36),Z2859⟩,⟨⟨Z745,Z4127,Z745,Z745⟩,Z1543,Z2425,(R u121 (R u93 Z3149 93) 121)⟩,⟨(R Z948 u67 67),(R u36 Z1751 36),Z2626,Z3443⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3811,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1198,(R u121 Z2106 121),Z2783⟩,⟨⟨Z579,Z4045,Z579,Z579⟩,Z1390,(R (R Z2274 u100 100) u112 112),Z2910⟩,⟨⟨(R u65 Z828 65),Z4148,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u93 Z1573 93),(R u57 Z2506 57),(R Z3258 u123 123)⟩,⟨Z996,(R u36 Z1808 36),(R u36 Z2653 36),Z3512⟩⟩,⟨⟨⟨Z454,Z3854,Z454,Z454⟩,(R u121 Z1252 121),Z2156,Z2815⟩,⟨⟨(R u6 Z642 6),Z4067,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1414,Z2317,(R (R u121 Z2945 121) u123 123)⟩,⟨(R Z868 u2 2),(R u94 Z1626 94),(R Z2563 u58 58),Z3321⟩,⟨(R u93 Z1048 93),(R (R Z1900 u69 69) u102 102),Z2675,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3718,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1120 7),(R u71 Z1994 71),(R Z2724 u61 61)⟩,⟨⟨Z507,Z3883,Z507,Z507⟩,(R Z1345 u59 59),Z2198,Z2844⟩,⟨⟨(R u7 Z706 7),Z4114,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u93 Z1471 93),Z2394,Z3096⟩,⟨(R Z924 u3 3),(R u36 Z1704 36),Z2593,Z3385⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3776,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1158,(R u57 Z2074 57),Z2754⟩,⟨⟨Z553,Z4031,Z553,Z553⟩,Z1378,(R u36 Z2232 36),(R Z2884 u64 64)⟩,⟨⟨(R (R Z787 u72 72) u112 112),(R (R Z4132 u48 48) u112 112),(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,(R Z1560 u29 29),(R Z2431 u112 112),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨Z952,Z1763,Z2639,Z3471⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3824,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1210 u72 72),Z2117,(R (R Z2803 u102 102) u126 126)⟩,⟨⟨Z607,Z4052,Z607,Z607⟩,Z1394,Z2287,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z835 65),Z4153,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1579,(R u121 Z2523 121),(R Z3263 u123 123)⟩,⟨Z1002,(R u36 Z1820 36),(R u36 Z2657 36),Z3546⟩⟩,⟨⟨⟨Z466,Z3861,Z466,Z466⟩,(R u121 (R u93 Z1260 93) 121),Z2164,Z2820⟩,⟨⟨(R u70 Z664 70),Z4071,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1420,Z2325,(R u121 Z2980 121)⟩,⟨Z880,(R u1 Z1647 1),Z2568,Z3331⟩,⟨(R u6 Z1069 6),(R u6 Z1920 6),Z2682,Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3724,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u7 Z1129 7),(R u71 Z2002 71),Z2730⟩,⟨⟨Z516,Z4016,Z516,Z516⟩,Z1351,Z2209,Z2849⟩,⟨⟨(R u71 Z721 71),Z4118,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u94 (R u93 Z1510 93) 94),Z2399,(R Z3100 u123 123)⟩,⟨Z931,Z1727,(R Z2615 u59 59),Z3415⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3784,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1181,(R u57 Z2081 57),(R u62 Z2762 62)⟩,⟨⟨Z563,Z4037,Z563,Z563⟩,Z1382,Z2239,Z2889⟩,⟨⟨(R u1 Z795 1),Z4139,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u93 Z1564 93),(R u57 Z2490 57),Z3231⟩,⟨Z976,Z1789,(R Z2645 u123 123),Z3491⟩⟩,⟨⟨⟨Z427,Z3828,Z427,Z427⟩,(R u57 Z1220 57),(R Z2140 u58 58),Z2807⟩,⟨⟨(R u93 Z616 93),Z4056,(R u93 Z616 93),(R u93 Z616 93)⟩,Z1404,(R Z2302 u61 61),(R u121 Z2933 121)⟩,⟨⟨Z847,Z4158,Z847,Z847⟩,(R (R Z1609 u30 30) u64 64),(R u121 Z2531 121),Z3308⟩,⟨(R u93 Z1032 93),Z1852,(R u36 Z2661 36),Z3566⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3866,(R Z473 u66 66),(R Z473 u66 66)⟩,(R (R Z1291 u30 30) u58 58),Z2168,Z2829⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z4076,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,Z1424,Z2329,Z3052⟩,⟨(R Z892 u66 66),(R u65 Z1675 65),Z2578,Z3339⟩,⟨(R u70 Z1089 70),(R u6 Z1925 6),Z2691,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3739,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1144 71),(R u36 Z2017 36),Z2745⟩,⟨⟨(R Z524 u67 67),Z4022,(R Z524 u67 67),(R Z524 u67 67)⟩,(R Z1370 u123 123),(R Z2220 u123 123),Z2855⟩,⟨⟨(R u71 Z729 71),Z4123,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1534,Z2420,(R u121 Z3142 121)⟩,⟨Z939,(R (R (R Z1745 u66 66) u100 100) u102 102),(R Z2620 u59 59),Z3427⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3792,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1190,(R u121 Z2098 121),(R u62 Z2770 62)⟩,⟨⟨Z575,Z4041,Z575,Z575⟩,Z1386,Z2259,Z2906⟩,⟨⟨(R u1 Z806 1),(R (R Z4143 u48 48) u112 112),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1569,(R u57 Z2499 57),(R (R Z3236 u59 59) u64 64)⟩,⟨Z986,(R Z1798 u67 67),Z2649,Z3501⟩⟩,⟨⟨⟨Z440,Z3835,Z440,Z440⟩,(R u57 Z1232 57),Z2145,Z2811⟩,⟨⟨(R u93 Z625 93),Z4060,(R u93 Z625 93),(R u93 Z625 93)⟩,Z1408,Z2306,(R u121 Z2941 121)⟩,⟨⟨Z858,Z4164,Z858,Z858⟩,(R u94 Z1615 94),Z2545,Z3317⟩,⟨(R u93 Z1039 93),(R Z1875 u5 5),Z2665,Z3572⟩⟩,⟨⟨⟨Z484,Z3875,Z484,Z484⟩,(R (R Z1295 u30 30) u58 58),Z2177,Z2835⟩,⟨⟨(R u94 (R u70 Z679 70) 94),(R (R Z4094 u48 48) u112 112),(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,(R u94 (R u93 Z1457 93) 94),(R u62 Z2346 62),(R (R Z3076 u58 58) u59 59)⟩,⟨Z898,(R u65 Z1682 65),Z2582,Z3372⟩,⟨(R u94 (R u70 Z1097 70) 94),(R u7 Z1973 7),(R Z2698 u100 100),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3713,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1110,(R u71 Z1988 71),Z2713⟩,⟨⟨Z503,Z3880,Z503,Z503⟩,Z1333,(R Z2195 u59 59),Z2840⟩,⟨⟨(R u7 Z700 7),Z4099,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u93 Z1466 93),(R (R (R Z2381 u102 102) u112 112) u126 126),Z3092⟩,⟨Z916,(R u36 Z1695 36),Z2590,Z3380⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3757,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1153 71),(R u57 Z2067 57),Z2751⟩,⟨⟨Z531,Z4027,Z531,Z531⟩,Z1375,Z2226,Z2863⟩,⟨⟨Z751,Z4128,Z751,Z751⟩,Z1544,Z2427,(R u121 (R u93 Z3150 93) 121)⟩,⟨(R Z949 u67 67),(R u36 Z1752 36),Z2627,Z3446⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3817,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1200,(R u121 Z2107 121),Z2786⟩,⟨⟨Z580,Z4047,Z580,Z580⟩,Z1391,(R (R Z2275 u100 100) u112 112),Z2911⟩,⟨⟨(R u65 Z830 65),Z4149,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u93 Z1575 93),(R u121 Z2516 121),(R Z3259 u123 123)⟩,⟨Z998,(R u36 Z1810 36),Z2654,Z3517⟩⟩,⟨⟨⟨Z457,Z3858,Z457,Z457⟩,(R u121 (R u93 Z1255 93) 121),Z2160,Z2817⟩,⟨⟨(R u6 Z644 6),Z4068,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1416,Z2320,(R u121 Z2974 121)⟩,⟨Z872,(R u94 Z1628 94),(R Z2565 u58 58),Z3323⟩,⟨(R Z1053 u69 69),(R (R Z1901 u69 69) u102 102),Z2677,Z3610⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3719,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1122 7),(R u71 Z1997 71),(R Z2725 u61 61)⟩,⟨⟨Z510,Z3884,Z510,Z510⟩,(R Z1346 u59 59),Z2201,Z2845⟩,⟨⟨(R u71 Z714 71),(R (R Z4115 u48 48) u112 112),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u93 Z1480 93),Z2395,Z3097⟩,⟨Z926,(R u36 Z1705 36),Z2594,Z3386⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3778,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1168,(R u57 Z2076 57),(R u62 Z2755 62)⟩,⟨⟨Z556,Z4032,Z556,Z556⟩,Z1379,Z2233,(R Z2885 u64 64)⟩,⟨⟨(R (R Z789 u72 72) u112 112),Z4133,(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,(R u93 Z1561 93),(R Z2432 u112 112),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62)⟩,⟨Z973,Z1783,(R Z2641 u123 123),Z3472⟩⟩,⟨⟨⟨Z417,Z3825,Z417,Z417⟩,(R Z1213 u72 72),Z2124,(R (R Z2804 u102 102) u126 126)⟩,⟨⟨(R u93 Z609 93),Z4053,(R u93 Z609 93),(R u93 Z609 93)⟩,Z1395,(R Z2297 u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z837 65),Z4154,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1585,(R u121 Z2525 121),Z3295⟩,⟨Z1003,(R u36 Z1822 36),Z2658,Z3550⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3862,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u121 (R u93 Z1261 93) 121),Z2165,Z2821⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z4072,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,Z1421,Z2326,(R u121 Z2981 121)⟩,⟨Z884,(R u1 Z1653 1),Z2570,Z3333⟩,⟨(R u6 Z1073 6),(R u6 Z1921 6),Z2684,Z3616⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3733,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u7 Z1130 7),(R u71 Z2003 71),Z2733⟩,⟨⟨Z519,Z4017,Z519,Z519⟩,Z1353,Z2214,Z2850⟩,⟨⟨(R u71 Z723 71),Z4119,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u94 (R u93 Z1512 93) 94),Z2401,(R Z3101 u123 123)⟩,⟨Z933,(R (R (R Z1741 u66 66) u100 100) u102 102),(R Z2616 u59 59),Z3417⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3786,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1184 u8 8),(R u57 Z2083 57),(R u62 Z2764 62)⟩,⟨⟨Z568,Z4038,Z568,Z568⟩,Z1383,(R u36 Z2243 36),Z2890⟩,⟨⟨(R u1 Z800 1),(R (R Z4140 u48 48) u112 112),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1565,(R u57 Z2493 57),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z977,(R (R Z1794 u67 67) u100 100),(R Z2646 u123 123),Z3495⟩⟩,⟨⟨⟨Z431,Z3829,Z431,Z431⟩,(R u57 Z1225 57),(R Z2141 u58 58),Z2808⟩,⟨⟨(R u93 Z618 93),Z4057,(R u93 Z618 93),(R u93 Z618 93)⟩,Z1405,Z2303,(R u121 Z2934 121)⟩,⟨⟨Z849,Z4159,Z849,Z849⟩,(R (R Z1610 u30 30) u64 64),(R u121 Z2532 121),(R (R Z3313 u112 112) u126 126)⟩,⟨Z1034,Z1866,Z2662,Z3568⟩⟩,⟨⟨⟨Z474,Z3868,Z474,Z474⟩,(R (R Z1292 u30 30) u58 58),Z2169,Z2830⟩,⟨⟨(R u70 Z674 70),Z4091,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1427,(R u62 Z2335 62),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨(R Z894 u66 66),(R u65 Z1676 65),Z2579,Z3341⟩,⟨(R u94 (R u70 Z1091 70) 94),Z1958,(R Z2694 u100 100),Z3656⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3742,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1146 71),(R u36 Z2023 36),Z2747⟩,⟨⟨(R Z525 u67 67),Z4023,(R Z525 u67 67),(R Z525 u67 67)⟩,(R Z1371 u123 123),(R Z2221 u123 123),Z2856⟩,⟨⟨(R u71 Z730 71),(R (R Z4124 u48 48) u112 112),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1539,Z2421,(R u121 Z3143 121)⟩,⟨Z942,Z1746,Z2621,Z3434⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3801,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1193,(R u121 Z2100 121),(R u62 Z2771 62)⟩,⟨⟨Z576,Z4042,Z576,Z576⟩,Z1387,Z2265,Z2907⟩,⟨⟨Z814,(R (R Z4144 u48 48) u112 112),Z814,Z814⟩,Z1570,(R u57 Z2502 57),Z3245⟩,⟨Z987,(R u36 Z1800 36),(R u36 Z2650 36),Z3505⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3837,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u121 Z1246 121),Z2152,Z2812⟩,⟨⟨(R Z628 u69 69),Z4062,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1409,Z2311,(R u121 Z2942 121)⟩,⟨⟨Z860,Z4166,Z860,Z860⟩,(R u94 Z1617 94),Z2548,Z3318⟩,⟨(R u93 Z1041 93),Z1889,(R u36 Z2666 36),Z3574⟩⟩,⟨⟨⟨Z490,Z3876,Z490,Z490⟩,(R u94 Z1307 94),Z2185,Z2836⟩,⟨⟨Z686,Z4095,Z686,Z686⟩,(R u94 (R u93 Z1459 93) 94),(R u62 Z2348 62),(R (R Z3078 u58 58) u64 64)⟩,⟨Z902,(R u65 Z1684 65),Z2583,Z3373⟩,⟨(R u70 Z1099 70),(R u7 Z1974 7),(R Z2699 u100 100),Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3715,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1116 7),(R u71 Z1991 71),(R Z2721 u61 61)⟩,⟨⟨Z504,Z3881,Z504,Z504⟩,Z1336,(R Z2196 u59 59),Z2841⟩,⟨⟨(R u7 Z703 7),Z4101,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u93 Z1468 93),Z2382,Z3093⟩,⟨(R Z919 u3 3),(R u36 Z1696 36),Z2591,Z3382⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3763,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1155 71),(R u57 Z2070 57),Z2752⟩,⟨⟨Z551,Z4028,Z551,Z551⟩,Z1376,Z2227,(R Z2880 u64 64)⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z4129,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1552,(R Z2429 u112 112),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨(R Z950 u67 67),(R u36 Z1754 36),Z2630,Z3469⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3818,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1202,(R u121 Z2109 121),Z2792⟩,⟨⟨Z593,Z4048,Z593,Z593⟩,Z1392,Z2276,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z832 65),Z4150,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u93 Z1576 93),(R u121 Z2519 121),(R Z3260 u123 123)⟩,⟨Z1000,(R u36 Z1812 36),(R u36 Z2655 36),Z3521⟩⟩,⟨⟨⟨Z460,Z3859,Z460,Z460⟩,(R u121 Z1257 121),Z2161,Z2818⟩,⟨⟨(R u6 Z648 6),(R (R Z4069 u48 48) u112 112),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1417,Z2323,(R u121 Z2975 121)⟩,⟨Z875,Z1638,(R Z2566 u58 58),Z3327⟩,⟨Z1057,(R (R Z1902 u69 69) u102 102),Z2678,Z3613⟩⟩⟩,⟨⟨⟨⟨Z141,Z3721,Z141,Z141⟩,(R u7 Z1124 7),(R u71 Z1999 71),(R Z2726 u61 61)⟩,⟨⟨Z512,Z3886,Z512,Z512⟩,(R Z1347 u59 59),Z2203,Z2846⟩,⟨⟨(R u71 Z717 71),Z4116,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u94 (R u93 Z1508 93) 94),Z2396,Z3098⟩,⟨Z928,(R u36 Z1707 36),Z2598,Z3388⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3780,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1172,(R u57 Z2078 57),(R u62 Z2758 62)⟩,⟨⟨Z557,Z4033,Z557,Z557⟩,Z1380,(R u36 Z2237 36),Z2886⟩,⟨⟨(R (R Z791 u72 72) u112 112),Z4134,(R (R Z791 u72 72) u112 112),(R (R Z791 u72 72) u112 112)⟩,(R u93 Z1562 93),(R Z2433 u112 112),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨Z974,Z1784,(R Z2642 u123 123),Z3479⟩⟩,⟨⟨⟨Z421,Z3826,Z421,Z421⟩,(R Z1215 u72 72),Z2126,(R (R Z2805 u102 102) u126 126)⟩,⟨⟨Z610,Z4054,Z610,Z610⟩,Z1402,(R Z2299 u61 61),(R u121 Z2931 121)⟩,⟨⟨Z840,Z4155,Z840,Z840⟩,Z1587,(R u121 Z2528 121),Z3297⟩,⟨Z1004,(R u36 Z1823 36),(R u36 Z2659 36),Z3563⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3863,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1269,Z2166,Z2823⟩,⟨⟨(R u70 Z668 70),Z4073,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1422,Z2327,(R u121 Z2982 121)⟩,⟨Z886,(R u65 Z1670 65),Z2573,Z3335⟩,⟨(R u6 Z1076 6),(R u6 Z1923 6),Z2686,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3735,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1139 71),(R u71 Z2004 71),Z2739⟩,⟨⟨(R Z521 u67 67),Z4019,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1356,(R Z2217 u123 123),Z2853⟩,⟨⟨(R u71 Z726 71),Z4120,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u94 (R u93 Z1513 93) 94),(R Z2404 u48 48),(R Z3102 u123 123)⟩,⟨Z935,(R (R (R Z1742 u66 66) u100 100) u102 102),(R Z2618 u59 59),Z3424⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3787,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1186 u8 8),(R u121 Z2093 121),(R u62 Z2767 62)⟩,⟨⟨Z569,Z4039,Z569,Z569⟩,Z1384,Z2252,Z2896⟩,⟨⟨(R u1 Z802 1),(R (R Z4141 u48 48) u112 112),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1566,(R u57 Z2496 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z979,(R (R Z1795 u67 67) u100 100),Z2647,Z3498⟩⟩,⟨⟨⟨Z433,Z3830,Z433,Z433⟩,(R u57 Z1226 57),(R Z2142 u58 58),Z2809⟩,⟨⟨Z619,Z4058,Z619,Z619⟩,Z1406,Z2304,(R u121 Z2939 121)⟩,⟨⟨Z854,Z4161,Z854,Z854⟩,(R (R Z1611 u30 30) u64 64),Z2537,(R (R Z3314 u112 112) u126 126)⟩,⟨(R u93 Z1035 93),Z1869,(R u36 Z2663 36),Z3569⟩⟩,⟨⟨⟨Z480,Z3873,Z480,Z480⟩,(R Z1293 u58 58),Z2170,Z2833⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z4092,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,(R u94 (R u93 Z1455 93) 94),(R u62 Z2337 62),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨(R Z896 u66 66),(R u65 Z1679 65),Z2580,Z3351⟩,⟨(R u70 Z1093 70),(R u7 Z1967 7),(R Z2696 u100 100),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3743,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1148 71),(R (R (R (R Z2059 u72 72) u100 100) u102 102) u112 112),Z2748⟩,⟨⟨(R Z526 u67 67),(R (R Z4024 u48 48) u112 112),(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1372 u123 123),(R Z2222 u123 123),Z2857⟩,⟨⟨(R u71 Z732 71),Z4125,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1540,Z2422,(R u121 (R u93 Z3144 93) 121)⟩,⟨(R Z945 u67 67),(R u36 Z1748 36),Z2623,Z3439⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3803,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1194,(R u121 Z2102 121),Z2776⟩,⟨⟨Z577,Z4043,Z577,Z577⟩,Z1388,(R (R Z2270 u100 100) u112 112),Z2908⟩,⟨⟨(R u65 Z821 65),(R (R Z4146 u48 48) u112 112),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u93 Z1571 93),(R u57 Z2503 57),Z3246⟩,⟨Z988,(R u36 Z1801 36),Z2651,Z3509⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3839,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u121 (R u93 Z1249 93) 121),Z2154,Z2813⟩,⟨⟨Z633,Z4064,Z633,Z633⟩,Z1410,Z2313,(R u121 Z2943 121)⟩,⟨Z863,Z1620,Z2551,Z3319⟩,⟨Z1043,Z1892,(R u36 Z2667 36),Z3575⟩⟩,⟨⟨⟨Z493,Z3877,Z493,Z493⟩,(R u94 Z1308 94),(R Z2191 u59 59),Z2837⟩,⟨⟨(R u7 Z691 7),Z4096,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u94 (R u93 Z1460 93) 94),(R Z2351 u48 48),Z3089⟩,⟨Z905,(R u65 Z1685 65),Z2584,Z3375⟩,⟨(R u94 (R u70 Z1100 70) 94),(R u7 Z1976 7),Z2700,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1118 7),(R u71 Z1993 71),(R Z2722 u61 61)⟩,⟨⟨Z506,Z3882,Z506,Z506⟩,(R Z1344 u59 59),Z2197,Z2843⟩,⟨⟨(R u7 Z704 7),Z4113,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u93 Z1469 93),Z2393,Z3095⟩,⟨(R Z921 u3 3),Z1701,Z2592,Z3384⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3775,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),(R u57 Z2072 57),Z2753⟩,⟨⟨Z552,Z4029,Z552,Z552⟩,Z1377,(R u36 Z2231 36),(R Z2881 u64 64)⟩,⟨⟨Z777,Z4131,Z777,Z777⟩,Z1553,(R Z2430 u112 112),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨Z951,Z1760,Z2633,Z3470⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3823,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1207,Z2112,(R (R Z2800 u102 102) u126 126)⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z4050,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,Z1393,Z2278,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z834 65),Z4152,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1578,(R u121 Z2522 121),(R Z3262 u123 123)⟩,⟨Z1001,(R u36 Z1817 36),Z2656,Z3545⟩⟩,⟨⟨⟨Z463,Z3860,Z463,Z463⟩,(R u121 Z1258 121),Z2162,Z2819⟩,⟨⟨(R u6 Z651 6),Z4070,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1419,Z2324,(R u121 Z2976 121)⟩,⟨Z878,Z1640,(R Z2567 u58 58),Z3328⟩,⟨(R u6 Z1063 6),(R u6 Z1918 6),Z2680,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3722,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u7 Z1127 7),(R u71 Z2000 71),Z2729⟩,⟨⟨Z513,Z4015,Z513,Z513⟩,(R Z1348 u59 59),Z2207,Z2847⟩,⟨⟨(R u71 Z720 71),Z4117,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u94 (R u93 Z1509 93) 94),Z2398,(R Z3099 u123 123)⟩,⟨Z929,Z1710,Z2607,Z3390⟩⟩,⟨⟨⟨Z368,Z3782,Z368,Z368⟩,Z1178,(R u57 Z2080 57),(R u62 Z2761 62)⟩,⟨⟨Z562,Z4035,Z562,Z562⟩,Z1381,(R u36 Z2238 36),Z2887⟩,⟨⟨Z792,Z4136,Z792,Z792⟩,(R u93 Z1563 93),Z2488,Z3211⟩,⟨Z975,Z1786,(R Z2644 u123 123),Z3488⟩⟩,⟨⟨⟨Z424,Z3827,Z424,Z424⟩,Z1216,(R Z2138 u58 58),Z2806⟩,⟨⟨(R u93 Z612 93),(R (R Z4055 u48 48) u112 112),(R u93 Z612 93),(R u93 Z612 93)⟩,Z1403,(R Z2301 u61 61),(R u121 Z2932 121)⟩,⟨⟨Z845,Z4157,Z845,Z845⟩,Z1595,(R u121 Z2529 121),Z3299⟩,⟨(R (R Z1025 u5 5) u29 29),(R u36 Z1825 36),Z2660,Z3564⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3864,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1277,Z2167,Z2824⟩,⟨⟨(R u70 Z670 70),Z4074,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1423,Z2328,(R Z2998 u126 126)⟩,⟨Z889,(R u65 Z1673 65),Z2577,Z3337⟩,⟨(R u70 Z1086 70),(R u6 Z1924 6),Z2688,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3737,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1142 71),Z2005,Z2742⟩,⟨⟨(R Z522 u67 67),Z4021,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1365,(R Z2219 u123 123),Z2854⟩,⟨⟨(R u71 Z727 71),Z4122,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R u94 Z1533 94) u126 126),Z2419,(R Z3103 u123 123)⟩,⟨Z937,(R (R Z1744 u66 66) u102 102),(R Z2619 u59 59),Z3425⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3789,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1187 u8 8),(R u121 Z2096 121),(R u62 Z2768 62)⟩,⟨⟨Z574,(R (R Z4040 u48 48) u112 112),Z574,Z574⟩,Z1385,Z2253,Z2903⟩,⟨⟨(R u1 Z804 1),(R (R Z4142 u48 48) u112 112),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1567,(R u57 Z2497 57),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z982,(R (R Z1797 u67 67) u100 100),Z2648,Z3500⟩⟩,⟨⟨⟨Z437,Z3833,Z437,Z437⟩,(R u57 Z1231 57),(R Z2143 u58 58),Z2810⟩,⟨⟨(R u93 Z622 93),Z4059,(R u93 Z622 93),(R u93 Z622 93)⟩,Z1407,Z2305,(R u121 Z2940 121)⟩,⟨⟨Z856,Z4162,Z856,Z856⟩,(R (R Z1613 u30 30) u64 64),Z2541,(R (R Z3316 u112 112) u126 126)⟩,⟨Z1037,(R Z1874 u5 5),(R u36 Z2664 36),Z3570⟩⟩,⟨⟨⟨Z481,Z3874,Z481,Z481⟩,(R (R Z1294 u30 30) u58 58),Z2175,Z2834⟩,⟨⟨(R u70 Z677 70),Z4093,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u94 (R u93 Z1456 93) 94),(R u62 Z2339 62),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨(R Z897 u66 66),(R u65 Z1681 65),Z2581,Z3357⟩,⟨(R u70 Z1095 70),(R u7 Z1968 7),(R Z2697 u100 100),Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u102 102),Z3746,(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u102 102),(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u102 102)⟩,(R u71 Z1150 71),(R (R (R Z2060 u72 72) u100 100) u102 102),Z2749⟩,⟨⟨Z527,Z4025,Z527,Z527⟩,(R Z1373 u123 123),Z2223,Z2858⟩,⟨⟨Z735,Z4126,Z735,Z735⟩,Z1541,Z2424,(R u121 Z3148 121)⟩,⟨(R Z947 u67 67),(R u36 Z1749 36),Z2624,Z3441⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3806,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1196,(R u121 Z2104 121),Z2780⟩,⟨⟨Z578,Z4044,Z578,Z578⟩,Z1389,(R (R Z2271 u100 100) u112 112),Z2909⟩,⟨⟨(R u65 Z824 65),Z4147,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u93 Z1572 93),(R u57 Z2505 57),Z3247⟩,⟨Z994,(R u36 Z1804 36),Z2652,Z3510⟩⟩,⟨⟨⟨Z451,Z3840,Z451,Z451⟩,(R u121 Z1251 121),Z2155,Z2814⟩,⟨⟨(R u6 Z638 6),Z4066,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1411,Z2315,(R u121 Z2944 121)⟩,⟨(R Z866 u2 2),(R u94 Z1624 94),(R Z2562 u58 58),Z3320⟩,⟨(R u93 Z1045 93),Z1895,Z2674,Z3578⟩⟩,⟨⟨⟨(R Z495 u3 3),Z3878,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1319,(R Z2193 u59 59),Z2838⟩,⟨⟨(R u7 Z694 7),Z4097,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u94 (R u93 Z1462 93) 94),Z2362,Z3090⟩,⟨Z907,Z1687,Z2588,Z3376⟩,⟨(R u70 Z1102 70),(R u7 Z1977 7),Z2704,Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)
