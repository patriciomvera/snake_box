import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2456280 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3359035) (lf 286725) (lf 286725)) (node (lf 837765199746654370) (lf 131956025983066) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042086981) (lf 1080992019110461608)) (node (node (lf 1812111379) (lf 3359079) (lf 1812111379) (lf 1812111379)) (lf 106114751766697) (lf 62128917192781) (lf 9298240007368016167084)) (node (node (lf 12684861589) (lf 14227767301) (lf 12684861589) (lf 12684861589)) (lf 12953526453) (lf 105180088500219139439820828) (lf 141303956185273)) (node (node (lf 8412526037914533249156) (lf 11274879016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139101174472877) (lf 1876069) (lf 3416479))) (node (node (node (lf 172037) (lf 3547567) (lf 172037) (lf 172037)) (node (lf 15906218155) (lf 136354877866086) (lf 15906218155) (lf 15906218155)) (lf 7047094345) (lf 13355938164155175485482)) (node (node (lf 117110136283283) (lf 3408241) (lf 117110136283283) (lf 117110136283283)) (lf 12148170915) (lf 46734814781461) (lf 7449927759)) (node (node (lf 10625756950164884652048) (lf 16912449541) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 32439015923739) (lf 139103053717709) (lf 208915598770236)) (node (node (lf 15503515811) (lf 125356405981236) (lf 15503515811) (lf 15503515811)) (lf 4228341791) (lf 1044961022799544484) (lf 3260687))) (node (node (node (lf 630829) (lf 3227987) (lf 630829) (lf 630829)) (lf 4228243495) (lf 128656552321218) (lf 68726792478821)) (node (node (lf 50031738740763) (lf 3539321) (lf 50031738740763) (lf 50031738740763)) (lf 103915996995749) (lf 189124053729352) (lf 13577312605488510992432)) (node (node (lf 6644097059) (lf 16643981319) (lf 6644097059) (lf 6644097059)) (lf 9224218816401005428890) (lf 53332555735073) (lf 1139548160517701820)) (node (node (lf 89464347826477860678582280) (lf 138550948364346) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691421873) (lf 1908841) (lf 3424547))) (node (node (node (lf 647215) (lf 3318163) (lf 647215) (lf 647215)) (lf 35737416622121) (lf 15906513101) (lf 139104396091627)) (node (node (lf 1946378261) (lf 3539327) (lf 1946378261) (lf 1946378261)) (lf 35737953542185) (lf 53332555817045) (lf 9445818464107210014928)) (node (node (lf 55528894308389) (lf 15033573472) (lf 55528894308389) (lf 55528894308389)) (lf 68723839311901) (lf 7181492323) (lf 141303956119745)) (node (node (lf 58827831877675) (lf 15704342600) (lf 58827831877675) (lf 58827831877675)) (lf 5033730115) (lf 57731139051561) (lf 3244331)))) (node (node (node (node (lf 548883) (lf 3506491) (lf 548883) (lf 548883)) (node (lf 3020251173) (lf 126458870415456) (lf 3020251173) (lf 3020251173)) (lf 125907840311491) (lf 1925227)) (node (node (lf 10403094675) (lf 3539303) (lf 10403094675) (lf 10403094675)) (lf 7084346957107568115856) (lf 132506252353741) (lf 9298240007367613317292)) (node (node (lf 2214846491) (lf 15033171973) (lf 2214846491) (lf 2214846491)) (lf 16711622837) (lf 123709890977997) (lf 16712007864)) (node (node (lf 56627600613411) (lf 125355600674856) (lf 56627600613411) (lf 56627600613411)) (lf 7084401006900703232156) (lf 13134568226422340206660) (lf 3383707))) (node (node (node (lf 1220741) (lf 3195205) (lf 1220741) (lf 1220741)) (node (lf 12684992677) (lf 138554169589866) (lf 12684992677) (lf 12684992677)) (lf 50032947060803) (lf 129207851638955)) (node (node (lf 117110136348821) (lf 3539313) (lf 117110136348821) (lf 117110136348821)) (lf 1466515) (lf 12544200348022960848916) (lf 132507192090799)) (node (node (lf 123708011454623) (lf 11274616839) (lf 123708011454623) (lf 123708011454623)) (lf 11584825526706189451290) (lf 9298167940976811344028) (lf 141304224768221)) (node (node (lf 26940786663461) (lf 136351522422836) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405471) (lf 61029808365607) (lf 3195157))) (node (node (node (lf 1417373) (lf 3178841) (lf 1417373) (lf 1417373)) (lf 11879702695) (lf 6241755211) (lf 68726792478765)) (node (node (lf 87421711769747) (lf 3391869) (lf 87421711769747) (lf 87421711769747)) (lf 846777897163571348) (lf 51133398212635) (lf 13577312604388730732592)) (node (node (lf 11476967587) (lf 12080021521) (lf 11476967587) (lf 11476967587)) (lf 35738222026797) (lf 15101304993) (lf 3129406)) (node (node (lf 97318121824393) (lf 123158187999296) (lf 97318121824393) (lf 97318121824393)) (lf 106115557171361) (lf 57731273498665) (lf 3309861))) (node (node (node (lf 1433759) (lf 3490145) (lf 1433759) (lf 1433759)) (lf 62125695672361) (lf 8707854109071898132676) (lf 130307900350669)) (node (node (lf 4093911069) (lf 1089553) (lf 4093911069) (lf 4093911069)) (lf 1405189058732695592) (lf 51133398294605) (lf 9445818464106941382832)) (node (node (lf 88255274414894044026257412) (lf 15436226662) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 95509714830349899919622172) (lf 7181459491) (lf 1157563659344150720)) (node (node (lf 10994520702001000833058) (lf 119860995244116) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1614019) (lf 66527500509225) (lf 3178801)))) (node (node (node (node (lf 1335429) (lf 3277119) (lf 1335429) (lf 1335429)) (node (lf 7315267629) (lf 138553498501216) (lf 7315267629) (lf 7315267629)) (lf 1026932878448541828) (lf 59930565173323)) (node (node (lf 1220629) (lf 3457387) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 5704933443) (lf 62129856929871)) (node (node (lf 1319071) (lf 15435874309) (lf 1319071) (lf 1319071)) (lf 16711622825) (lf 121510733455517) (lf 16980598971)) (node (node (lf 96218610196643) (lf 136350717116456) (lf 96218610196643) (lf 96218610196643)) (lf 9298010295745849426076) (lf 130307766132963) (lf 3195149))) (node (node (node (lf 319495) (lf 3162443) (lf 319495) (lf 319495)) (lf 1433647) (lf 58829979607107) (lf 9224444023324234301610)) (node (node (lf 10738630792) (lf 3473779) (lf 10738630792) (lf 10738630792)) (lf 33538661834789) (lf 14295793812) (lf 131957436235950)) (node (node (lf 15101075617) (lf 589831) (lf 15101075617) (lf 15101075617)) (lf 103916399583387) (lf 1843419) (lf 139105067049149)) (node (node (lf 31339370061861) (lf 116560715481146) (lf 31339370061861) (lf 31339370061861)) (lf 12819325087) (lf 1612349146718330918) (lf 3162395))) (node (node (node (lf 253969) (lf 3359067) (lf 253969) (lf 253969)) (lf 12819226795) (lf 6241755205) (lf 68727060930637)) (node (node (lf 102815008776339) (lf 3506557) (lf 102815008776339) (lf 102815008776339)) (lf 12819308723) (lf 1558296054712582170) (lf 141303419363561)) (node (node (lf 15235080355) (lf 12885426193) (lf 15235080355) (lf 15235080355)) (lf 33539064504349) (lf 141302345474257) (lf 141304224751857)) (node (node (lf 128105521160357) (lf 131954281152576) (lf 128105521160357) (lf 128105521160357)) (lf 141300197728417) (lf 66527500755017) (lf 3326247))) (node (node (node (lf 270353) (lf 3260771) (lf 270353) (lf 270353)) (lf 91882494582086001678942224) (lf 1504262754050629706) (lf 139104396091621)) (node (node (lf 6241624093) (lf 12080021509) (lf 6241624093) (lf 6241624093)) (lf 16711622837) (lf 68725718605853) (lf 679987)) (node (node (lf 125905692565667) (lf 16107315312) (lf 125905692565667) (lf 125905692565667)) (lf 103916399665325) (lf 15369789635) (lf 3187075)) (node (node (lf 129204361732267) (lf 128657088397396) (lf 129204361732267) (lf 129204361732267)) (lf 1859779) (lf 136905372803303) (lf 3375413)))) (node (node (node (node (lf 1597603) (lf 3408193) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307651620) (lf 136354743648356) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1884354) (lf 61030076801067)) (node (node (lf 10182981046450943836164) (lf 3342701) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 3959840787) (lf 12470404363979179180050) (lf 7584210991)) (node (node (lf 1318945) (lf 16107044869) (lf 1318945) (lf 1318945)) (lf 33539064487963) (lf 139103322218709) (lf 1135045110511911098)) (node (node (lf 127005338443943) (lf 12080185396) (lf 127005338443943) (lf 127005338443943)) (lf 4362592315) (lf 128108474179749) (lf 3326221))) (node (node (node (lf 368657) (lf 3490127) (lf 368657) (lf 368657)) (lf 7449485359) (lf 129206375243971) (lf 62129722712165)) (node (node (lf 101165808386184) (lf 3424633) (lf 101165808386184) (lf 101165808386184)) (lf 11363464596172608782356) (lf 8120967253) (lf 62129856946257)) (node (node (lf 2885984291) (lf 15301640199) (lf 2885984291) (lf 2885984291)) (lf 7010609527555859234970) (lf 15034171550) (lf 139104127525053)) (node (node (lf 89462576903014139050622984) (lf 126456320278586) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 11806208975238779568160) (lf 131407277777063) (lf 3178785))) (node (node (node (lf 385031) (lf 3539291) (lf 385031) (lf 385031)) (lf 16040583343) (lf 13758980293) (lf 110016382146554406048989228)) (node (node (lf 981871590655615122) (lf 3408255) (lf 981871590655615122) (lf 981871590655615122)) (lf 12349489318) (lf 14832853147) (lf 132507057660081)) (node (node (lf 29139809902627) (lf 14227767313) (lf 29139809902627) (lf 29139809902627)) (lf 35738221977645) (lf 6913040483) (lf 141304224686273)) (node (node (lf 8560118009301034123400) (lf 14630469704) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933595480224) (lf 62129454227529) (lf 3457321))) (node (node (node (lf 1319057) (lf 3391845) (lf 1319057) (lf 1319057)) (lf 132503030849709) (lf 53331750412361) (lf 139104396091565)) (node (node (lf 14832345243) (lf 12885426181) (lf 14832345243) (lf 14832345243)) (lf 1515689) (lf 68725987057741) (lf 1859763)) (node (node (lf 125906229469349) (lf 16912621692) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021021) (lf 15504007331) (lf 3260675)) (node (node (lf 102816082649251) (lf 123159932829786) (lf 102816082649251) (lf 102816082649251)) (lf 55530505150531) (lf 132506789388457) (lf 3522869))))) (node (node (node (node (node (lf 155655) (lf 3391803) (lf 155655) (lf 155655)) (node (lf 1053937981860438178) (lf 136354072559706) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97926090784102505085681668) (lf 1117020816129425576)) (node (node (lf 5570207763) (lf 3408231) (lf 5570207763) (lf 5570207763)) (lf 132503030833321) (lf 62128917192777) (lf 8855504637150434525356)) (node (node (lf 14832345237) (lf 14228168788) (lf 14832345237) (lf 14832345237)) (lf 136902151184565) (lf 105181121517887267174711324) (lf 17181909224)) (node (node (lf 8412526040113556504708) (lf 116559507521576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139101174472861) (lf 59930430972003) (lf 3449251))) (node (node (node (lf 303109) (lf 3424579) (lf 303109) (lf 303109)) (node (lf 11879686309) (lf 138553901154406) (lf 11879686309) (lf 11879686309)) (lf 7047028745) (lf 138004750246123)) (node (node (lf 12147990677) (lf 3441009) (lf 12147990677) (lf 12147990677)) (lf 12148170899) (lf 6241820693) (lf 7449927727)) (node (node (lf 123705863954589) (lf 16912523388) (lf 123705863954589) (lf 123705863954589)) (lf 11584834534455804051498) (lf 139103053717661) (lf 208915598639164)) (node (node (lf 15503581351) (lf 126455917625396) (lf 15503581351) (lf 15503581351)) (lf 11732417495893935505438) (lf 1062975421309026468) (lf 3293455))) (node (node (node (lf 9887797121271134814212) (lf 3277139) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449468967) (lf 1679437) (lf 59930565189709)) (node (node (lf 50031738707987) (lf 3187075) (lf 50031738707987) (lf 50031738707987)) (lf 99517816152213) (lf 1549304248956256328) (lf 111225344864161882050265136)) (node (node (lf 6644129827) (lf 16912449543) (lf 6644129827) (lf 6644129827)) (lf 9224227823600260169882) (lf 1585320401323032608) (lf 1153060608667254972)) (node (node (lf 89464347826477860678565896) (lf 12885491776) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 141300197744829) (lf 62129454243941) (lf 3178789))) (node (node (node (lf 9961593105864873607174) (lf 3375457) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695688745) (lf 14832738501) (lf 132507057873101)) (node (node (lf 4093878299) (lf 57349) (lf 4093878299) (lf 4093878299)) (lf 66524816023605) (lf 53332555817037) (lf 9445818464107210014896)) (node (node (lf 55528894341157) (lf 15301640209) (lf 55528894341157) (lf 55528894341157)) (lf 68723570810925) (lf 6913024067) (lf 141303419248833)) (node (node (lf 58827026554915) (lf 16107044936) (lf 58827026554915) (lf 58827026554915)) (lf 6644342851) (lf 66528037642313) (lf 3260715)))) (node (node (node (node (lf 548899) (lf 3522875) (lf 548899) (lf 548899)) (node (lf 7315234859) (lf 128657893703776) (lf 7315234859) (lf 7315234859)) (lf 125908377182403) (lf 61030211084387)) (node (node (lf 12013707411) (lf 3359083) (lf 12013707411) (lf 12013707411)) (lf 8855234388183685070992) (lf 123159329734800) (lf 1957999)) (node (node (lf 4228128799) (lf 15033475168) (lf 4228128799) (lf 4228128799)) (lf 12953526441) (lf 139103322218715) (lf 140754200363192)) (node (node (lf 56628003282983) (lf 126455112319016) (lf 56628003282983) (lf 56628003282983)) (lf 9298023808194401697964) (lf 13134568226422340206628) (lf 3227913))) (node (node (node (lf 1351813) (lf 3227973) (lf 1351813) (lf 1351813)) (node (lf 15906218149) (lf 136355548954736) (lf 15906218149) (lf 15906218149)) (lf 58829979623499) (lf 9224444023324234498250)) (node (node (lf 7822230220957683957892) (lf 3359091) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550824099) (lf 121510330671253) (lf 132507192058031)) (node (node (lf 12953329821) (lf 12080021511) (lf 12953329821) (lf 12953329821)) (lf 11584834533905444192282) (lf 9298167940976811278492) (lf 141304224768189)) (node (node (lf 31338833174565) (lf 138550545711156) (lf 31338833174565) (lf 31338833174565)) (lf 12953575599) (lf 1612349146718330978) (lf 3227925))) (node (node (node (lf 1679517) (lf 3277145) (lf 1679517) (lf 1679517)) (lf 12819243183) (lf 7315497035) (lf 68727060930661)) (node (node (lf 102815008792731) (lf 3416479) (lf 102815008792731) (lf 102815008792731)) (lf 828761849185206420) (lf 50033349713947) (lf 132507192107241)) (node (node (lf 12013838499) (lf 12080783412) (lf 12013838499) (lf 12013838499)) (lf 35738222026781) (lf 17248821457) (lf 25636487230)) (node (node (lf 128104984289447) (lf 125357211287616) (lf 128104984289447) (lf 128104984289447)) (lf 141300197728441) (lf 66528037642343) (lf 3211559))) (node (node (node (lf 11678236816) (lf 3514795) (lf 11678236816) (lf 11678236816)) (lf 62126769446957) (lf 5436465227) (lf 130307900350637)) (node (node (lf 6241394717) (lf 1187973) (lf 6241394717) (lf 6241394717)) (lf 12953526453) (lf 68725718605909) (lf 9445818463007429755056)) (node (node (lf 95119098552483) (lf 15704342545) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187757) (lf 106993846205060452603936802) (lf 1157563658807279808)) (node (node (lf 10994736874783114616866) (lf 123159530176596) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13624713411) (lf 132506789404901) (lf 3211569)))) (node (node (node (node (lf 1597573) (lf 3309887) (lf 1597573) (lf 1597573)) (node (lf 4094009381) (lf 126459138850916) (lf 4094009381) (lf 4094009381)) (lf 1026937276495052932) (lf 59930565173291)) (node (node (lf 29139004465171) (lf 3506539) (lf 29139004465171) (lf 29139004465171)) (lf 3557187619) (lf 5704933395) (lf 7584211047)) (node (node (lf 12819095707) (lf 15436128358) (lf 12819095707) (lf 12819095707)) (lf 1531963) (lf 139103053766861) (lf 16846250203)) (node (node (lf 11342766243) (lf 138549740404776) (lf 11342766243) (lf 11342766243)) (lf 9298023808193998979228) (lf 128108474425541) (lf 3244301))) (node (node (node (lf 9740205138888510980100) (lf 3195211) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3288719403) (lf 12175256455500821782594) (lf 9224435015574619766954)) (node (node (lf 12349341844) (lf 3252619) (lf 12349341844) (lf 12349341844)) (lf 29140480991253) (lf 120960574849172) (lf 131407344877742)) (node (node (lf 8265006124671624773776) (lf 14227767303) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105015911276699) (lf 15101288607) (lf 141304224653533)) (node (node (lf 26940786647049) (lf 119859250413626) (lf 26940786647049) (lf 26940786647049)) (lf 864796144299262110) (lf 1612349146651181094) (lf 3195163))) (node (node (node (lf 385041) (lf 3391835) (lf 385041) (lf 385041)) (lf 16040452267) (lf 7315497029) (lf 68727060930605)) (node (node (lf 120409073901723) (lf 3539325) (lf 120409073901723) (lf 120409073901723)) (lf 12819308711) (lf 1558295504352788506) (lf 132507192074417)) (node (node (lf 12013887651) (lf 12886089792) (lf 12013887651) (lf 12013887651)) (lf 68723570860085) (lf 123709890896033) (lf 141304224751841)) (node (node (lf 128104447385737) (lf 136352327729216) (lf 128104447385737) (lf 128104447385737)) (lf 7121298999747529801888) (lf 66527500754985) (lf 3375401))) (node (node (node (lf 401425) (lf 3309923) (lf 401425) (lf 401425)) (lf 91882494649641645491191824) (lf 1712209) (lf 132507057823949)) (node (node (lf 10805813403) (lf 12080685108) (lf 10805813403) (lf 10805813403)) (lf 12953526441) (lf 53332555767885) (lf 203416228479026)) (node (node (lf 125906229436579) (lf 16643981329) (lf 125906229436579) (lf 125906229436579)) (lf 103916399665309) (lf 15369789603) (lf 3195139)) (node (node (lf 102815948431523) (lf 131955623329876) (lf 102815948431523) (lf 102815948431523)) (lf 15235375299) (lf 132506789404841) (lf 3391797)))) (node (node (node (node (lf 106663500726404) (lf 3440961) (lf 106663500726404) (lf 106663500726404)) (node (lf 11879686315) (lf 138553766936676) (lf 11879686315) (lf 11879686315)) (lf 5436416069) (lf 13355938164705535475786)) (node (node (lf 12147925139) (lf 3285391) (lf 12147925139) (lf 12147925139)) (lf 11289668610479358230546) (lf 1744981) (lf 7449960551)) (node (node (lf 53330676293663) (lf 16107217008) (lf 53330676293663) (lf 53330676293663)) (lf 33539064422427) (lf 123709890928797) (lf 2072701)) (node (node (lf 15503532199) (lf 116560312827956) (lf 15503532199) (lf 15503532199)) (lf 4362592303) (lf 130307497435301) (lf 3162383))) (node (node (node (lf 630801) (lf 3178833) (lf 630801) (lf 630801)) (lf 3154468903) (lf 129207314784459) (lf 68727060930667)) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (lf 11363446580124630417428) (lf 8120868937) (lf 62129856946225)) (node (node (lf 6644080675) (lf 15435874311) (lf 6644080675) (lf 6644080675)) (lf 9224227824150620029098) (lf 1843297) (lf 1153060609606910172)) (node (node (lf 89464347826477860678582308) (lf 128655343566906) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 11806208975238779502624) (lf 15638257831) (lf 3211553))) (node (node (node (lf 647175) (lf 3178845) (lf 647175) (lf 647175)) (lf 8781505959783715651750) (lf 14832738507) (lf 110016824881924623630434348)) (node (node (lf 981886983818403986) (lf 3441023) (lf 981886983818403986) (lf 981886983818403986)) (lf 12752191654) (lf 14698504347) (lf 141303419314385)) (node (node (lf 55528894275619) (lf 14228267092) (lf 55528894275619) (lf 55528894275619)) (lf 35738221977629) (lf 7181475939) (lf 141304224555201)) (node (node (lf 8560118009301034107016) (lf 15033172040) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933327044768) (lf 62129454227497) (lf 3522857))) (node (node (node (lf 1450129) (lf 3424613) (lf 1450129) (lf 1450129)) (lf 106114751783081) (lf 62127843434569) (lf 139104127590605)) (node (node (lf 10805813397) (lf 12885991488) (lf 10805813397) (lf 10805813397)) (lf 16711622825) (lf 68725987057693) (lf 16779067570)) (node (node (lf 125906229502117) (lf 98967321215016) (lf 125906229502117) (lf 125906229502117)) (lf 106115557138605) (lf 15772442819) (lf 3293443)) (node (node (lf 129204361715875) (lf 125358956118106) (lf 129204361715875) (lf 129204361715875)) (lf 55531042021443) (lf 136904835899561) (lf 3178809))))) (node (node (node (node (node (lf 286727) (lf 3440955) (lf 286727) (lf 286727)) (node (lf 1053944579064422562) (lf 138553095848026) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 97926681079912863791333380) (lf 1117024664621465768)) (node (node (lf 3422773267) (lf 3424615) (lf 3422773267) (lf 3422773267)) (lf 132504104607917) (lf 101553310987325458780586000) (lf 9298240007368015970476)) (node (node (lf 14832607389) (lf 14630469637) (lf 14832607389) (lf 14832607389)) (lf 12416622761) (lf 105181121531399715324264476) (lf 140754200363192)) (node (node (lf 8412526040113757855876) (lf 119858042454056) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100905971885) (lf 59930162520101) (lf 3482023))) (node (node (node (lf 565253) (lf 3490115) (lf 565253) (lf 565253)) (node (lf 12685025453) (lf 131957099724906) (lf 12685025453) (lf 12685025453)) (lf 12101532530700077006856) (lf 131407546245291)) (node (node (lf 14295474325) (lf 3457393) (lf 14295474325) (lf 14295474325)) (lf 1532083) (lf 5704818709) (lf 110620845065368920025317422)) (node (node (lf 12953329823) (lf 139271) (lf 12953329823) (lf 12953329823)) (lf 11584834534455804051482) (lf 9298167940976811344076) (lf 1711436585126035516)) (node (node (lf 1035923583082487970) (lf 128654940913716) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 12953575611) (lf 1062977070777794724) (lf 3326223))) (node (node (node (lf 1417361) (lf 3391829) (lf 1417361) (lf 1417361)) (lf 7449600047) (lf 5436448843) (lf 59930565189677)) (node (node (lf 10404224882845128286226) (lf 3219847) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996881045) (lf 1794139) (lf 13577312605488510795824)) (node (node (lf 87650737709102135901454371) (lf 11274616849) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1548349) (lf 15101305041) (lf 3129454)) (node (node (lf 128104447402149) (lf 116561118134336) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744801) (lf 66527500755045) (lf 3195173))) (node (node (node (lf 1302673) (lf 3408225) (lf 1302673) (lf 1302673)) (lf 62126769446959) (lf 15906480325) (lf 132507057873069)) (node (node (lf 6241361947) (lf 1089543) (lf 6241361947) (lf 6241361947)) (lf 66524279119913) (lf 68725987057755) (lf 8892402629997261095088)) (node (node (lf 88253503491431971867082756) (lf 15302008932) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570810909) (lf 6913024035) (lf 1157563659344281824)) (node (node (lf 58827831894059) (lf 16643981384) (lf 58827831894059) (lf 58827831894059)) (lf 6644392003) (lf 66528037642281) (lf 3309867)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277117) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3288703013) (lf 131956428636256) (lf 3288703013) (lf 3288703013)) (lf 125908377247941) (lf 61030211084363)) (node (node (lf 12013756563) (lf 3391851) (lf 12013756563) (lf 12013756563)) (lf 8855301943827497287824) (lf 131955422757008) (lf 62129856929895)) (node (node (lf 4228112411) (lf 15301640197) (lf 4228112411) (lf 4228112411)) (lf 136902151184553) (lf 121510733455565) (lf 16980599019)) (node (node (lf 10846892702916925472774) (lf 128654135607336) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 9298023808194401697948) (lf 13134550210374361710628) (lf 3293449))) (node (node (node (lf 1613957) (lf 3342661) (lf 1613957) (lf 1613957)) (node (lf 15906349229) (lf 138554572243056) (lf 15906349229) (lf 15906349229)) (lf 50033081278531) (lf 9224444023324234498218)) (node (node (lf 12416458901) (lf 3391859) (lf 12416458901) (lf 12416458901)) (lf 12550824083) (lf 14765695172) (lf 131407411994799)) (node (node (lf 15100813469) (lf 12482723847) (lf 15100813469) (lf 15100813469)) (lf 103916399648939) (lf 9298154428528259072156) (lf 139105067180253)) (node (node (lf 31339370061863) (lf 105565599039546) (lf 31339370061863) (lf 31339370061863)) (lf 12953575583) (lf 13208364209916567371814) (lf 3277077))) (node (node (node (lf 1679533) (lf 3293529) (lf 1679533) (lf 1679533)) (lf 16040468655) (lf 6241787981) (lf 62129722662989)) (node (node (lf 102814874558611) (lf 3441021) (lf 102814874558611) (lf 102814874558611)) (lf 846776247694688404) (lf 1558296054712647754) (lf 132507192107217)) (node (node (lf 11476983971) (lf 12482723857) (lf 11476983971) (lf 11476983971)) (lf 68723839311931) (lf 15101206689) (lf 25636487230)) (node (node (lf 128105521160359) (lf 126456722931776) (lf 128105521160359) (lf 128105521160359)) (lf 106115557105825) (lf 62129454243913) (lf 3227943))) (node (node (node (lf 1187857) (lf 3162467) (lf 1187857) (lf 1187857)) (lf 62126769446953) (lf 7449747535) (lf 139104127639757)) (node (node (lf 4093878293) (lf 11274616837) (lf 4093878293) (lf 4093878293)) (lf 12416622761) (lf 51133398294557) (lf 811091)) (node (node (lf 99517145063587) (lf 15704662122) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187741) (lf 15504023779) (lf 1157561459784024256)) (node (node (lf 96218878664867) (lf 125358553464916) (lf 96218878664867) (lf 96218878664867)) (lf 15235326147) (lf 136904835916005) (lf 3309873)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 7315234853) (lf 128658162139236) (lf 7315234853) (lf 7315234853)) (lf 8412670172895966150788) (lf 59930564976683)) (node (node (lf 46732801122323) (lf 3195245) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 6107586627) (lf 62129856897103)) (node (node (lf 1302683) (lf 15704342533) (lf 1302683) (lf 1302683)) (lf 34638710399019) (lf 139103053766813) (lf 16846250171)) (node (node (lf 127004935774371) (lf 102266661453876) (lf 127004935774371) (lf 127004935774371)) (lf 1564735) (lf 130307497681093) (lf 3260685))) (node (node (node (lf 92368641532036) (lf 3342667) (lf 92368641532036) (lf 92368641532036)) (lf 3288719399) (lf 12175328513094859710530) (lf 9224444022773874507946)) (node (node (lf 12349243528) (lf 3375481) (lf 12349243528) (lf 12349243528)) (lf 31339638464533) (lf 120960574849172) (lf 1974385)) (node (node (lf 1335331) (lf 14630469639) (lf 1335331) (lf 1335331)) (lf 105015911211163) (lf 1843359) (lf 141304224653501)) (node (node (lf 57727649128485) (lf 123157785346106) (lf 57727649128485) (lf 57727649128485)) (lf 1581121) (lf 15638257891) (lf 3244315))) (node (node (node (lf 647185) (lf 3440987) (lf 647185) (lf 647185)) (lf 12819226791) (lf 7315628109) (lf 68726792429645)) (node (node (lf 120409073868947) (lf 3359103) (lf 120409073868947) (lf 120409073868947)) (lf 104465954128038) (lf 14832853195) (lf 132507191877809)) (node (node (lf 8338730055520019054755) (lf 589841) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570860077) (lf 1153045214430625952) (lf 141304224751809)) (node (node (lf 6789194545579406164104) (lf 138551351017536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595545776) (lf 57731273269289) (lf 3408169))) (node (node (node (lf 663569) (lf 3342691) (lf 663569) (lf 663569)) (lf 91882494649641645356941328) (lf 53331750412365) (lf 132507057823917)) (node (node (lf 10537361557) (lf 12482723845) (lf 10537361557) (lf 10537361557)) (lf 1581241) (lf 68725987057749) (lf 2056419)) (node (node (lf 99517413531813) (lf 16644186232) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021045) (lf 15772475619) (lf 3219847)) (node (node (lf 129204227498147) (lf 136353669906516) (lf 129204227498147) (lf 129204227498147)) (lf 1613893) (lf 136904835915945) (lf 3424565)))) (node (node (node (node (lf 1089541) (lf 3473729) (lf 1089541) (lf 1089541)) (node (lf 11611234469) (lf 128658296356966) (lf 11611234469) (lf 11611234469)) (lf 44535120437257) (lf 13355938164705535475754)) (node (node (lf 14295408787) (lf 3309935) (lf 14295408787) (lf 14295408787)) (lf 1482931) (lf 5704933397) (lf 7449960527)) (node (node (lf 53330676293661) (lf 16643981317) (lf 53330676293661) (lf 53330676293661)) (lf 34638576115739) (lf 139103322218701) (lf 68726792364093)) (node (node (lf 11745419427) (lf 119858847760436) (lf 11745419427) (lf 11745419427)) (lf 4362592287) (lf 1062977070778040516) (lf 3211535))) (node (node (node (lf 368669) (lf 3211601) (lf 368669) (lf 368669)) (lf 4228243499) (lf 129207314768067) (lf 62129722712141)) (node (node (lf 50029725442067) (lf 3473785) (lf 50029725442067) (lf 50029725442067)) (lf 11363464594523139899412) (lf 8120967241) (lf 62129856913489)) (node (node (lf 2886000675) (lf 15704342535) (lf 2886000675) (lf 2886000675)) (lf 9224227824150620029082) (lf 6510321745) (lf 1153060609606910140)) (node (node (lf 89464347790445215167578120) (lf 131953878499386) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 11806208975238511067168) (lf 15504007335) (lf 3277089))) (node (node (node (lf 385055) (lf 3277149) (lf 385055) (lf 385055)) (lf 1450033) (lf 15906480331) (lf 110016824868412175078228012)) (node (node (lf 1286173) (lf 3473791) (lf 1286173) (lf 1286173)) (lf 12752142502) (lf 1126020867820175514) (lf 141303419314353)) (node (node (lf 29140078370853) (lf 14630469649) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311925) (lf 6778806339) (lf 141303956250849)) (node (node (lf 1400875) (lf 15301640264) (lf 1400875) (lf 1400875)) (lf 9445602263833815416992) (lf 66527500738633) (lf 3162411))) (node (node (node (lf 1712273) (lf 3457381) (lf 1712273) (lf 1712273)) (lf 132503030849705) (lf 62128917192783) (lf 139104127590573)) (node (node (lf 12684894365) (lf 589829) (lf 12684894365) (lf 12684894365)) (lf 2039993) (lf 68725718556749) (lf 2039929)) (node (node (lf 6641602578041397330052) (lf 102265856147496) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557138589) (lf 15772442787) (lf 3326211)) (node (node (lf 129205167055019) (lf 126458467762266) (lf 129205167055019) (lf 129205167055019)) (lf 55530505183301) (lf 136905372803241) (lf 3211577))))) (node (node (node (node (node (lf 286739) (lf 3473723) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 125359358771296) (lf 1417261) (lf 1417261)) (lf 117111747289283) (lf 1117024664621449384)) (node (node (lf 5570256915) (lf 3457383) (lf 5570256915) (lf 5570256915)) (lf 132504104607913) (lf 101553901283135817486237712) (lf 9298226494919463764140)) (node (node (lf 1302559) (lf 14630821978) (lf 1302559) (lf 1302559)) (lf 136901614280873) (lf 123709890978005) (lf 17181909176)) (node (node (lf 1368103) (lf 123156577386536) (lf 1368103) (lf 1368103)) (lf 139100905971869) (lf 55531981545509) (lf 3547567))) (node (node (node (lf 1122437) (lf 3178821) (lf 1122437) (lf 1122437)) (node (lf 15906250925) (lf 136355146301546) (lf 15906250925) (lf 15906250925)) (lf 1663051) (lf 130307900137643)) (node (node (lf 14295670933) (lf 3482023) (lf 14295670933) (lf 14295670933)) (lf 1466531) (lf 51132995510293) (lf 132507192090855)) (node (node (lf 15100813471) (lf 1187847) (lf 15100813471) (lf 15100813471)) (lf 11584834534455803985946) (lf 8265136760400524181660) (lf 141304224768237)) (node (node (lf 1384489) (lf 131953475846196) (lf 1384489) (lf 1384489)) (lf 106115691405487) (lf 1892455) (lf 3178773))) (node (node (node (lf 1679505) (lf 3424597) (lf 1679505) (lf 1679505)) (lf 11879702699) (lf 5167996997) (lf 68726792478797)) (node (node (lf 10404368998033204142098) (lf 3375485) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163571364) (lf 51133398278171) (lf 13577312605488242360368)) (node (node (lf 11208532131) (lf 11275477032) (lf 11208532131) (lf 11208532131)) (lf 35738222026805) (lf 17248821469) (lf 25636487230)) (node (node (lf 101716705222823) (lf 119859653066816) (lf 101716705222823) (lf 101716705222823)) (lf 106115557171377) (lf 57731273498697) (lf 3227941))) (node (node (node (lf 1433745) (lf 3473761) (lf 1433745) (lf 1433745)) (lf 35737416605737) (lf 15906611405) (lf 139104127639781)) (node (node (lf 2214830101) (lf 139269) (lf 2214830101) (lf 2214830101)) (lf 66524816023593) (lf 53332555816989) (lf 9445818464107209818288)) (node (node (lf 88255274378863047984037892) (lf 15435874321) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 95507501207548606221221916) (lf 7181459523) (lf 1157563659344281792)) (node (node (lf 58827831861283) (lf 16912449608) (lf 58827831861283) (lf 58827831861283)) (lf 11880144581317376901187) (lf 62129453998121) (lf 3522861)))) (node (node (node (node (lf 1204357) (lf 3309885) (lf 1204357) (lf 1204357)) (node (lf 4094042157) (lf 136354475212896) (lf 4094042157) (lf 4094042157)) (lf 954875284410613892) (lf 61030211084331)) (node (node (lf 97866870849683) (lf 3441003) (lf 97866870849683) (lf 97866870849683)) (lf 1466419) (lf 6107603027) (lf 7584211051)) (node (node (lf 12819112095) (lf 15301910628) (lf 12819112095) (lf 12819112095)) (lf 16711688377) (lf 139103053766869) (lf 16980599003)) (node (node (lf 10847144907794593103878) (lf 131952670539816) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 9298023808194401632412) (lf 13134568226422339960868) (lf 3178765))) (node (node (node (lf 73735) (lf 3457353) (lf 73735) (lf 73735)) (node (lf 8707709976289488486564) (lf 138555109113976) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829979639883) (lf 8781713157805590528170)) (node (node (lf 101165808386184) (lf 3424627) (lf 101165808386184) (lf 101165808386184)) (lf 1482805) (lf 14765695124) (lf 131957436268718)) (node (node (lf 123708011454621) (lf 12885426183) (lf 123708011454621) (lf 123708011454621)) (lf 103916399648923) (lf 9298167940976408625308) (lf 139105067180221)) (node (node (lf 57728185999399) (lf 12482838586) (lf 57728185999399) (lf 57728185999399)) (lf 12819325103) (lf 1612345848116297766) (lf 3293461))) (node (node (node (lf 918828892453732484) (lf 3342681) (lf 918828892453732484) (lf 918828892453732484)) (lf 11745452199) (lf 7315529805) (lf 62129722662957)) (node (node (lf 120409073885339) (lf 3473789) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163456660) (lf 1558296054712647706) (lf 132507192107185)) (node (node (lf 12013854883) (lf 12483436602) (lf 12013854883) (lf 12013854883)) (lf 33539064504365) (lf 17248821409) (lf 25636487230)) (node (node (lf 128104447402121) (lf 128655746220096) (lf 128104447402121) (lf 128104447402121)) (lf 141300197728433) (lf 62129454243881) (lf 3309863))) (node (node (node (lf 139273) (lf 3228003) (lf 139273) (lf 139273)) (lf 91880723694654925561987088) (lf 7449731147) (lf 139104127639725)) (node (node (lf 6241361941) (lf 11275378728) (lf 6241361941) (lf 6241361941)) (lf 1515701) (lf 68725718605901) (lf 811059)) (node (node (lf 125905424130211) (lf 16107044881) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472891) (lf 15772459235) (lf 3162371)) (node (node (lf 102816082665643) (lf 126458065109076) (lf 102816082665643) (lf 102816082665643)) (lf 1663171) (lf 128108608659625) (lf 3277107)))) (node (node (node (node (lf 1597587) (lf 3375425) (lf 1597587) (lf 1597587)) (node (lf 7315365933) (lf 131956697071716) (lf 7315365933) (lf 7315365933)) (lf 1892547) (lf 61030076801099)) (node (node (lf 46732801187861) (lf 3309933) (lf 46732801187861) (lf 46732801187861)) (lf 3959840803) (lf 6107586579) (lf 7584211023)) (node (node (lf 1564831) (lf 15704563818) (lf 1564831) (lf 1564831)) (lf 34638710399003) (lf 123709890928845) (lf 16846119099)) (node (node (lf 11745435815) (lf 105565196386356) (lf 11745435815) (lf 11745435815)) (lf 35738356244511) (lf 130307766132933) (lf 3293453))) (node (node (node (lf 237585) (lf 3408207) (lf 237585) (lf 237585)) (lf 4228259887) (lf 120410282221763) (lf 1941613)) (node (node (lf 12349341832) (lf 3408249) (lf 12349341832) (lf 12349341832)) (lf 11363464596172608782372) (lf 6510256201) (lf 62129856946281)) (node (node (lf 2617548835) (lf 15033171975) (lf 2617548835) (lf 2617548835)) (lf 138001528610987) (lf 1794207) (lf 141304224522429)) (node (node (lf 57728185999397) (lf 125356808634426) (lf 57728185999397) (lf 57728185999397)) (lf 11806208975238779568176) (lf 16040927463) (lf 3277083))) (node (node (node (lf 253959) (lf 3490139) (lf 253959) (lf 253959)) (lf 16040452263) (lf 14027432139) (lf 68726792429613)) (node (node (lf 837756402579759250) (lf 3383707) (lf 837756402579759250) (lf 837756402579759250)) (lf 12752191666) (lf 16846135515) (lf 141303419347177)) (node (node (lf 1351717) (lf 1187912) (lf 1351717) (lf 1351717)) (lf 68723570860061) (lf 1859683) (lf 141304224686305)) (node (node (lf 8560118009301034123428) (lf 14227767368) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595545760) (lf 66528037642341) (lf 3424553))) (node (node (node (lf 1187977) (lf 3375461) (lf 1187977) (lf 1187977)) (lf 106114751783085) (lf 62127843434573) (lf 139104396091597)) (node (node (lf 12684861595) (lf 12483338298) (lf 12684861595) (lf 12684861595)) (lf 16711688377) (lf 53332555767837) (lf 2056371)) (node (node (lf 125905692598437) (lf 16912449553) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021037) (lf 15504007363) (lf 3227907)) (node (node (lf 129205167038635) (lf 138552693194836) (lf 129205167038635) (lf 129205167038635)) (lf 55530236715075) (lf 136905372803301) (lf 3473717)))) (node (node (node (node (lf 73733) (lf 3522881) (lf 73733) (lf 73733)) (node (lf 12684992683) (lf 131956831289446) (lf 12684992683) (lf 12684992683)) (lf 4899512329) (lf 13355938164705535279146)) (node (node (lf 117108525670547) (lf 3375473) (lf 117108525670547) (lf 117108525670547)) (lf 12550840499) (lf 51132995624981) (lf 7449960495)) (node (node (lf 10625612834976808796176) (lf 16644087928) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 34638576050203) (lf 139103322218653) (lf 208915598770268)) (node (node (lf 127005338427555) (lf 123157382692916) (lf 127005338427555) (lf 127005338427555)) (lf 4228341807) (lf 1062977070778040484) (lf 3244303))) (node (node (node (lf 630813) (lf 3342673) (lf 630813) (lf 630813)) (lf 7449468971) (lf 119860459299010) (lf 62129722712109)) (node (node (lf 50031738724379) (lf 3506553) (lf 50031738724379) (lf 50031738724379)) (lf 11363464596172608667668) (lf 189122443116616) (lf 13577312605488510992464)) (node (node (lf 3422871587) (lf 16107044871) (lf 3422871587) (lf 3422871587)) (lf 9224227824150619963546) (lf 6510321697) (lf 1153060609606779068)) (node (node (lf 89464347826474012186542088) (lf 136351925076026) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 11806208974138999439392) (lf 1071984270166999206) (lf 3293473))) (node (node (node (lf 647199) (lf 3342685) (lf 647199) (lf 647199)) (lf 26941189365801) (lf 14027432133) (lf 132507057873125)) (node (node (lf 2214830107) (lf 3506559) (lf 2214830107) (lf 2214830107)) (lf 1515577) (lf 1810525) (lf 132506789224625)) (node (node (lf 55528357437477) (lf 15033171985) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311917) (lf 6778806307) (lf 141303956250817)) (node (node (lf 32438613270563) (lf 15435874376) (lf 32438613270563) (lf 32438613270563)) (lf 1597507) (lf 66527500738601) (lf 3195179))) (node (node (node (lf 1204243) (lf 3539301) (lf 1204243) (lf 1204243)) (lf 132504104607919) (lf 62127843418185) (lf 9298240007368016167116)) (node (node (lf 14832378013) (lf 1089608) (lf 14832378013) (lf 14832378013)) (lf 106115288703145) (lf 68725718556701) (lf 206716307046456)) (node (node (lf 8412490009117514285188) (lf 105564391079976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139101174472885) (lf 8634112179769926238370) (lf 3350935)) (node (node (lf 129205167022243) (lf 128657491050586) (lf 129205167022243) (lf 129205167022243)) (lf 55531042054213) (lf 1117024664621465828) (lf 3277113))))))
set_option maxRecDepth 524288 in
private def p2456280 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec03c87450e922f4c1ca894f07b60e644a94bd997b223243c088b712ae2f1c2f186fe97b301ec03c87230e3e0d14325863b07ba25944b689530ade2dcc37d829d12952f5e5e7897517ab258425e895697a72e6c349896d12d21c545364bd195aa21925e7c07900ee2f3617e80b6975b2eb4032850f0a3214e25e5c68d0ac216aa5e2c09117892f2605082cc978f01e403b82df016d2f161fa84b0978705845434bb9977225825e0c2a506792eb65d68bbd12c12efe34987448f0722143c188db0e892ef65dc895a977718dc2c44bb9896e255a5d6c547175a25d45dbc2fd0e0d2ed646d8bb391762212252c7f110ee0aec252858c976301e403b8baf85ea02da5d6c95b175712ec4ab4ba9812212a25d3c3450e452e960b082be974709b40e04ba184da1b025cfc68b0b55076603d807705f607625cec97117371a3c3a24b338ab618e43478b330b152e6617d82d8972f0d143a04a7394e6162a5cac70f0a161cfa5c9c3990e9115fe2bf86fa903f23841dc87878f0e207a5c8ca3f16fd2e3e0d486c0947f28fc43d4b8d85e20a741634b8b89061afa5c4c4830d912e1e03d8077033607525c2c4df09652e0e1fe858897031d5c3a14b7f8c821c825bec8db0e8d2dee2ad86390bae16223b9c8c50ee529ae241868f0d7d1dd63ba83fb14d5297e52f806296f31a6c2d64b7785c60a441a382b68f1f1e3c0214a41872a1d1a45cca4111712dd62ee877187fe16223b7c7710edd2dce1ae872296e30ffc2c48a4110f520c60f081e7099e133405f80c3086210ac52a474b87321d2a1c6c8c310610e2e1c6804907152b6e3ac8b71159219dc56d4b718e7e1cf42918b02963f122458f41d983360762564c38315912dbe230845f0b392db6355819f0b7d2dae17982d496cf2d9c5b4c51d0cf61cea5b3cae30e761cf428f8ac896cb29dc21f4b6388c6103a20ac46308292d4e5a98b6196c226042ed89dc96c3179c2ec898896bf1aac3744b5396a6285a5accb550cf619f45ac4b5d8ada16825adcb550cf219dc5acca67009e2d5e1c1873e96ab1cec39e838114cd2d4e4f185e1131d2d465a889df0bc2262a5a8c5c70b922602533c51514cd2d3e1858131016d2d361bf82c88fb31a2c3a647858fb21e143fcc8bd0dfd1e963fc87a50dfd2d2e14383d49693064c16c482f914e20ba5a3c8d50bc61e2445a86fe968b153c05b4b438452013a5a0c2df0e0d2cfe16f8708967b2adc4634b3b910221da408c911155e24321d1c06307461e8444d8810967305e42fc859e966f15bc37d4acf85fe2b3a3d2c78711811dfe031877f0f492cd61a9832496672c8c3a24b318df218b2597c3e908312cb638986fa96570bc43844b298ce6013a3edc7870fb52c9e35087448faf22ec3eb4b258e922c8e55b887696432c743914aaf804a008c5574b1f8ce61baa581c67716052c7651f87f496371a4c58cc5590b552c5e2ac85ae962b156434985c30b592c4e1d28aee9623066c2df4b0f90f21f52431c745156e218a586c25500d52c2e2f8870296130bc43834b078fe62062236c46d0e892c1618187068fe7232c3f94879919621e2581c679009d2c0654d87468b671a6c2d94aff94762bf63c188b895f71fa43d8c8c30f611ece46287b295f3192c2e18a8695ef2a543f84af58e8a09141d14af3850e0f6a578c37506792bbe15282d695db10340274aeb853a0bc416b4ae9869a1c8a573c7850fb12b9637987f111ae22aa571c67d009d2b862fa8adf861a1c1256ec78911aa1d1256dc5210e752b663918ad7916e2b5646588c895a71d843814ad1853a0bac16b4aad955a1f62567c28707b92b3634585be95971e1c3fc4ac98702013a563c8b711961fcc15d4ac5853a0bb416c4ac38eaa1c1a560c7530e0d21164658844957f0c1c3844abd90fa1fda55dc5610d3616aa55cc8b5156f235c46a4ab5910222d2559c8b91176228a558c4e50e452abe2ac858c955b229c45e4aab87320eda00ec01d05520a9c00d47cd91661f32554c2f70e092a9e19188018f122002552c2911547008c01082ba95430bdc3834a9f8cce2a76386873c953722ec46d4a998ac21bca54bca95116929c653887f2952b1e2446a874895270a7417882d8952317c4547c75d0e052a363db87e391361f8a545c29106a60ada440c8d711012a261ff858c950f15642c54a8586f6013a541c48f0de529de22d8a76904f20c44618826950316842cf84650cea013a53fc5a10b3e11942074a7d8ab618e430e488b91ae222a53dc25900d529e62ad86208fa7220446b87d294ef117439d4a758ae61bea539c87914e3232c45b4887914e221a522ca45001929be0ab85a290fb1e1443e4a6d8aea1bea535c773001929a62d1859d0bf605f2533c513009d29961bc866c94c718b431a822d08ba013a530c43b009d297e3ce8a5d8086296e3ba879094b31a342d6476f8ede003252bc57b087a18ca52ac00d00861dbc461878e94a7230c3b74a518bae162a526ca4d0f35293e4188a4d918620ea336c66f0cda013a525c64b14930d743904a4787fe276a522c0630ee623143ce4a438f3a018a520c71f147f1e0c4664a3d87da0fac3154a3b8b961bfa2dec5bd05b928e62eb86fe946f029c2584a359346172c4d34a339466286451085c3145528ce5198a130b96285a519c5c50bae287a518c029011203d406b8065009d) (ReplayFast.packedGroup 6 0x1f4640a87d080c72184031477b90c21dea426c86110991efe43087be8f1b21843c647af90c21eba3f7c89b0fdd1e5644d87948efb226c3be477991361de23f3c8b30fcd1e8e45987a28eef22cc3bb47c791661f1a3d5c8b30f551e2e459878a90a3231444a4833918a20ca3efc8c50fbd1f1646287c48f5323143d4456b918615aa3eec8c30fb91bce45d86f287cf22ec1f3414591760512421c8cb185d210646588529007232c401483791ae20da410c8d710a10866410821890172084405447190d611c23ccc86b0f3120e643588568de722bc379483791561bca412c8b10de515ae436856a904721d42b547ef90e215aa3f3c86f0ad51f06439856a8933210c24c47a390821262238c83908e11e8641b847087cf208c1f34799904a0f9a14dc7ef053508663f38218828b1f040a240638f46018a3cac7a100c5010e3cc80428f271e4c021477d8f2a010a006c77d00191dee3bd800c8ef31de400647778eee003264fc5cb0ba2278a541c55b1505314638a8c509677156459d4b5b8eb22d6a598c715166130de2ac8c36990f15bc64345b38ac216ca64ec7110e7d2b7e2fd8ade988f0a9c6234c3585ea30d2578c29f15e12f0e2e48bc296db15e45b6427380e609ca138c07304e109d60398274823f01c408f412180e2048204cc021013109be039826e82d3008c0b44165804605920b3c02302cd0636018818c831f00c40c74405804a1012201c0250805121603a84848067007c019448780ea121a64dc75518cd30c603e8c3096c700b45b141d98bea076220ac02d0829104e0168412891701f4245448d80fa1232055c02901550a2e03d828a851301ec144428d80f60a32207c02d081d06160158184826701e40994a578e26295a208c02d0821060e015818282ff00ac0bf4181805606020bec02b02f9110622c844099330a946254c97809a0e4a64ac75f18b1324e0988554953323543a348ad919622b454c4c918cc21cf2633c71118cd323e2fa8708914f17043844891914e2242646c6250b3d322e45a8ab71735322631384dc98f70adc3fac8bb0fe931d60bb859e911b232c446479d98f627aa3c8cc790d3a018c3ce88c50f2231d432486470085321e334862b08b21672642c1150679320e3318665009d3206336873c98ff07dc19d4c7d93ea31ee25e89d68f371e6c0314c7989f631de1b2872298eb1c8438f836506c613e40214c7381de0ae23cbc04310c21e5a638cafd0dfd31be31d8720914b13944f44867914a229c4334c6d8bf61c22635c12f07b131a62ac89ec8ee71dcc0064a5b84de010c52d87ea96632cc419d482b916620aa414c8c51051319e1b7873c98cb18e44f84c6389ca1c7a464c8cb11921c82630c21d0675317e34d8744949b121c526806298bb07fc19d4c5b85e62c4a62cc5fd0e09315e360872118ab2b544504c538ba2275a628c343067603dc5314b298c6e1b22340c675165119fe33f804d0d01313e2c5858f0aba100a626c7130c59312e0cd82d49893176c5d04c4783420b72580c04b00921a0a442cb0111092aae4c38a0d136a09b45554c458e2e1bea621c3b114f531062918521009d30fe28e851f009d30f6025804d071130ee08b83b29873120c34685cd0c761afa61bc5c50dfe2ad42d74c35875a0b5a53fca7f186700b42d04c3188c2122a617c8ad0de530b60b7859e985700a401684b0985326c44d784b71369309e2fb85a495070ffc541858910fa22c2610c16118422f0a612c5590ab62872611c0f709b91e6e461879a98432af415b444187d6110259dc5ab1676162260fc029005a12ca60ec291056d306e320871e9833061c2d74c1784da1b22423c8bb108d2fd635f8bf51141305638b8c0290f722ec43d4c0d981a2372609c75f161530463af8b04981f17dc3844c0d910e16aa314c6290685302e349868f12d215d44b64c09811a035a603c56d180b0a7437d4c03854a1bea600c30b07a52fd64658bf495732ae43a24bff97e61d2254dc6f30e8a2a6c4574bfd832a16fa5fdc39505a92fe62b787150df52fde2f685be97eb232438f4bf395721bfa5d6c68f175a2e6a5efc07d00f62f7a5f8c8a711492fbe14f86fa97db0a8c37d4beb887e18ca5f4c63917cf156c2c54be58bde16723cfc79f00c52f8e2f5859c97c31a2c3734bdf8ce21b9a434c86b10d12f665ec86fe97bb18ec38f4bdb85ee0f6a529c3530e451ee60068a530f7122e651c864b11712f662f1895697af1d145da85b0975b1afc46ac8d511ae227a57fc0a701711e065e387808f132cf439147818f022bfc4b88bad12f22f3c4ba84df00fa01ec37f85c10f121bac37486370d162f0638f8bb1967a1d123c4cbcf175a151c5d887688f032bfc4b88bad12f22f3c26f807d00f601e403288b5116e1e243c088d511921d143a487230e3e1a2c1ca83450c6e1b9c2a387690a720f4c26c84d705d6252c1a98bc1129d2f4e45c86fe95ff2eb44bc8bcf12ea137c4758bd70a8e2f6416f8bd3053a0a9415382a91296253c00d8353082e1c8c4b48aff11992f4e16f8bdb12a60bac179894b128e179437f88b5116e1e243c088d511921d143918bd306a6253a5edcbdb0f1223543a2874917a60e644a74bdb85be22d446386ff16e617944a582ed128d2f6603d807917b21bdc5ed88d50f12231c391871f068a18ec1ee896d12a61c541a6894e97b7)) (q (ReplayFast.packedGroup 6 0x21e46b98d75897a27726b9c2e50522156c0b0858b056e18dc3068345062e1d0c26f84d09ae321e43f9858d178a0aea6aac59f1aaa27226b7ca031adb12f44ec4d6b8ace35a624a88429acf062c0c48a449acb17a437f4d5582ae2dda489cbb7122628444858961130e283c4cf8d3505ca282c6aa8a090ba6355e34d8ab995721bfa6aacd551aae236c6b1cafd1abf1bfc2f489da9aaf25843a48b9b073228346ab89c89aab17042f586ff19162832489cbb71226353e6988a2e9a8b1bfc2f489e69a6312f44f34913922634564d48917897a2662489cd311a2a244c46d88e10fea2ecc57e8787122e26446a289d307320d1c6b182e1076e06d460e4d459a161a6c2b089e517bf17542d5491799b6174c6a749138b4e1d243a2891307321a2c34d867117be1b843718d55050a245c6198d449a2b34c42e08d1511b623843fa8bb315fa1e1c6af8d6305c61bfa6b1c3470732247c4ba89911a6a0b8451383b7183a06a45bc4d5f9a62345446d8afd176617046af89d31576342a6afc5c11a9d34563a4874507321a6c68a84bd11fd245e37a856f122e2b6a6aac8fb1a6a273a698cd311abe0e641a3874911b623843fa8afd0f0e352c2b68d5505c62ddc37f83b7036a336a6aac347132235541708671183a055c2cf4d4b868e28844c58d4b05c62ddc6b0c1b5076d357e6988d5f1ac2236c46e88df15fa2fc4434856d185600d46b18975132227944e98d0b1aae28ac34785e709061afc31b859d081a2b243a184df0956150c08c80b09ac712f466d8d4f12ae270c2f28d5713c5358668a84bd12ae270c47f8d571736278a6afca211abb12f44ef4d578ada30cc338859d1aae10343758ac9050a31043a14d5b8b4216746acc22b02f9355e5b7848a9a8b31045b78d449a6317046988399068e1d2446d88e115fa1e1c6a585eb1a9e35564c88d251455352613683b69a6334c447f84bd1a8d34c62e082911a92236c46e88df0fea2bf45f888691a9617ac01a8d4f13ca274c51584830d1e1b1c69882df016e354e08885389a6309744ba8c2b1a62137c2908543159204646a8c2f507b9353e37f8d4d85ca336a6a5ca2113160b9437f4d499a2a2e6c25e89df0bd6278a6a3cd0b13a5351656487429a870d3c6a0c15d056d34fe0e181c1026e063a69ec2f7139134d638686671a6a310439d4d3b892e12540608a449a730bdc4e14d37944a120c4f04d358cfa15bc386873d0452087c2d1863308162d92699c6f3099a133c54d8563088a11ac05f8435071a1e3a691c5ed0bee348c2418a1e9a6312bc25680910b2e0ae41a2874292271d243a2839912262e6c34d8a1e9a5f15b44e289f30ce21b8c2df859f050a06840be4d2d93e22e6c4f94d298ade1c34333862b0e761cf453b8d289a57201442a8831064534263a48d090732271a694c1050a4d349e2fb859e9a4b09b417083b69a4717b44ef4d2191b6236447087f510061e1c68fc2b9064a0ee406f80810212347606380990f561ed254dc5610d362a6a68dc8d90e89346617b89d091ff270c4f088ff12ae33ea489c9130d2628944e88971123633ea489c91312d2273467d8a1c9a2f15b42ce4d158e8a1a2c4e98d0b17361a6c5158a210ce217ac2b6859d0dc210342454d138b16290c3218a5c9a231d243a2869d0c8619141a88d0f87420e7c52f4d0d8df20b5a685c91f12ea33ec5134d098e8a2e6c34d8a0105ee27f4683c5f10e0934160618a549a072e6c4c74d0191b21d2267fc7ab0f2533f62f88a0899f71c3467a85230a4233e63368ac90e7933de148884299eb1c3439d873f070619b2679c2a7034933c642188d899df047c3be87bc99db1eec08f4ce98aba33a2675c39915ee2bc2674c55f1489339e419843499cb339417382e312f533964bf82e5132d2bc61a38af099c707c43184ce187d212c266fca0f09ca280a628c1ff18a111f6240847d14bd3376054837d0591336e4c384bd13013366340804f081a168a66bc1ff190618b266acc830c55334e31a88eb04012de62b08b7899a31a3430d4ccf822a035a666cc25199719042c44cc98ab61622659ccb3144a190450b4c33805630ca663c53900d216dc3584cc585421bea661c57b0df533062ed85e5143132fe16482cf054205fa01ac077006932f601a80b8996718ec3258a14946315bc205843d096618ac47584dd0cd228c2658ccab1966192c50384e513f5232e4658cb10e3d32ee65a852b095932e60168cb78816006a65ac4b1020612b2610c7810a1a3082659ccab19631c841a9899f09ca2672657c21b0c5932b61f5840719492d9e00a82a316cd32ae529871f0c962682654cb1d0e41329e26e8ca50096035a652c62b11d61a2246bc14911ad328e2f286fe994305845454c2f8b86262a610c4d50a2223ac0274b6781422d6e16582c9045205fa58dc43d0876135420884ac9197232c38f4af185220b840b082b691ef0a9c154886e91d718ac110863491af08740be48cb936a13944d948c582be2a1a433c54310ce1b22461c5c9184122ee3ad8b6691671c3c5ad48b18b862c6a457c91b003522ae481801a913723ec00d48959246006a43ac90b003521ce48f801a90e3245c00d486f91fe006a436c8f3003521ae487801a90c323bc00d485791ee006a429c71115e12056475801a806b009c01a403380de00bc0194043902a010a006c8150019) (q (ReplayFast.packedGroup 6 0x37126e3c06f00e6070a6e2c4b713c908e611c82430375370e1fa85a28fc71ed43db87770fc636ac0f54b558e1e2d526e0c575189936fe1ff858e9b6b23ec581866d1b6936f634989cc951b031c54681ea9b77273c5cd89d09b73272c68a85f70d2627426dbca170d1e28526dac9cf0d1e27426d9c70f0a2a2d5a6d8c6c10d7e098c23e4daf927e0bf46d6c5f70e0936ae24885670de536a658382b89b4f15f40fa8c4c9b4b0d1c08d83b89b4712dc4c04d4f85220d4404b82b8966700345db8b331a9d368608883d89b3f0ae407083249b3b187422586209ab316842ce81471ab1365e3d987df03d60ca404080c699f3061c0dd4cb78ada197c67c41a18d16248c5cd869b1b2e28b4511809f0ada17ac2df85a1034232da6cdc56f0cd6168a6cbc97912462e6c34d8a2d14461a04690c56d19f317ac2cf4b33966633e2689c64d09021afa685c55b0d3e344a681c11f0a8533061488399068e3482599c70f0a1e307c6818d9705ca0b844ba89d31a162d644598a19145605846608b329b2f365c5cecd030e1e143c39f83450e76307c1898d9b1b3a1e946cf8b590cce19c45ce896c9b3f143c60f896519f622cc50a8b9b142d1e960b085df0f4a30726cec50f183e25d468588b3173628aa6cdc70f0a1e1cfc39d822d071204042574d9982c2163a6cbc70f0a1e1cfc1a282911b2b364c46d4d038e1e143c39f83450e76307c1488313128e264468188db1b263394611c383159229dc23284dd184612ca681c50f183e251c3a4839912fe33ec4598d031319364e3fa8d918572363e04884ae9b1b28b43498a229a3f23843c388d91006236c3fa829107320d1c68f45038086217c2814cf999f2260a690c2b9064a0edc1dc808101be098404c87ab0f3d33e6481895b0e1e0a442628cf913da2d644e28399068e0b84690874899f3240c4ad870f02c233ac4e288b313e6176c59989f119ea144c28a8cf892271c3c287873f0e7608b460f89130cce19ec0278d8b81ee040426e84410965244e387850f0e7e1cec1168c1f122604040278a7709ba308e0448cce922708b42878c1f0e1e12cc2328411009e0fac611400d922600346c34d89845205f26c3c99f1336361625b8998801b244c0068bb71afb35f45074d7f959623046af4d7d93d6350e25d89da9a5f202c4704a9d9542272227bc5ed0bee11165048693141900364898a9d088a0032279c4f709e62972696c2e51a530a446a1444589721112684c2bb09431bb4250858c888b2a7417289e913ee101445b88b510f21fcc4208ab70e921d141cc8d09088a27b2684c68b1a5227c46968b9b0d3627bc2f58d2e888b0e644e2893312b22404481895b05ca05842ef8c1d1a120d1418b89f10e1a33d439e84df0c6e133c376858a880b1bfc2f489d6801b00345db8a2e801b003422243e387c61012222c74907320e545db891f13a6097e17a821985ae0b6c15382a90036105c29c80690349003646f886911b2210446d829106262edc4fa891d128225cc501848f09c21bcc26784cd0aae02fc06180c1084e003450c8219144e1c3469486670e7a1cec3198105043e094c293820108c605242d1421987ca236442088e1106215a4215842f0c221dcc3b7878f14860d3c0ae825f043100361f28ceb0ab6157c3b9800d0f7620d408f8543088a11ac21a4d618922124c3b74d3d896e27623dcc7b9023d34564e585ed139933f625b89c2953b260c5db84b91321244e4898a9d1422242c4b08987140e267c0b0829119fa283c17285df0dfe22dc3f98af1139233ec505855b1ae133f64c3896112161c1c3818cfd141633ec67589c899fb170416f8291130e05842ad8d711032236469e831307320d1c3a38aab0d3633f254eca9d176e34526a3cd6b1086346624b877696170e641738bfe953b244c1488b0b1a32351c1728a9d143625944878a1519f6272c1cc83470e92236c47087f515fa1e1c15b8d610dfd2a760b082e50522177c37f88b70fe60adc45a8ab70e920c5c54e8a051af71fcc15d8091108212bc6b884df0dda133a54ec16105ca1fcc15b83450bbe2a726bcc8fb12a6273c386873d0e7e148c3364a9d8fe60aec048884110f212c42578d7107ea137c376858f099e18dc54e89fe9ae7196c02188989a8f35e46758d471ae628ba6a3cceb176e351a6b9caa113a934665858913132626244a388ef131a33ec4bf83990e92236c57e8bb71322339468c86fe9a2307ac3f187ac96172c2c6884d198bba2602688ccdb176e26425d6c63909062eb2585c9131616286c68885c10bbe1c0c5174d1199d627544908977128634245508a2e9a1305842ad82e50dfe22dc45a88790fe62adc2c58d1118392c2e6b98b0b0b821c0c50c85e113c92c2e6b98d7902c22ccc6bd88d919d61d1434d869d0e920e7c1d081610ab635fc3fb87f110fa20842c5858d0c861914306802507ea35f4256870709be346468484d1161602fc6c1c9671276297a6bfcd7f05220aec04884af096214846c0c3e9082135ee6b98d7902c22ccc6758d7b1aff0b7c3838d7d923e25d44e98a2b15b61bdc61a85389af705842ad82911ae135e65db8a189ae735cc2ef8d778bd227726b9c2e50522126c37f88b7116a21e43f98ab70e921d141d0839f0d3a35cc4fd893512ba27642ad81610f2a20dc2c682bb01060fdc24c4d7385ca1bfc45b87f31082) (ReplayFast.packedGroup 6 0x1f440068e091bba35b4707cbb7140538265db8399072a382414883530e3611d42728a53119a1fd415c8ca1012223dc4e98e0d85ea12bc25884630a5600d407f80b891ef12f44ee84b10816270c47b878d85ea0b5a23ac39f0742126c1488353126a25745018e0d119a231c46887f515fa2adc43482b90dfe11d42f2803f09f6039c3c64e0d8732271c483839514a6137c17a87e69c1717042cf4e099c1237746ef89e89bbb13946ee4e09976e291663e839f07420a441a984f514a612e446688c7140624744a089730fea208455b848f183a0ae43a284cd0de6056404a846f07ca2912700c5590b921632599c10d1bd12a7604080830652210c11e87c08fa32ccc262800d0fa2261c7008aa705ca0b8454e8a0e954f27ac4af89091bb60a441a98a530e42137c22a8aa71b2637e44028e0381ca0c92700c3991392380c1728e009c070e644e483a110b638065508a0e9bf314043be885c90b7216c6b1cd631199216e4f583530f4a257c484829114a61c8426f8d93100a1fbc0778d7f05711fbe22a829106a6140442d885f10ba1ec40218d29041619243f88acb0652230406386ff000e002404385d30fde20da3e8cb33098a00343e88df91c020b7c3a488d915aa294c26f8e0905be260c47789471c063392704c70713213806476894505220d4c6cf874911b623643fa8ad51006307415c8a53064a0c8c1048139010213e43c987970efa1f1c3f287b702ce031c5bf805d03d537e66fc8e0105be0b94170874911b22b5452984df0e0e381670289d29c0f0af404080989c0b25d448f8e038fce14dc1d5806a9c0337e46ffcddb1b2937f62f687029b2b0a441a98a5309be36543a44dfb90060c926cfc29106a6367a2d4cddb05220d4c529872109f22a9c2d4874911b623643fa880315460ae4192877d01021eb404c4df9976e31f26cfcc79119a231c3fa88011b3d2a9e1488aa699ff33fc04c47d187321f446f5c97f19b62a844c847d1966600343e882df0e0e37aa6fbc091057937d621d84109be317dc5544deb801a2ccc3e882e505be0e544fa8deb118e2adc6f88df3923e1f9a6f8c2e513ea1d1416f83951bdd11c63ca84710f5a001c04c4def8d16247c26b82d70df20a9c1548c210036289c20b8ded8d3628826f5c9f5123e0e54676ca53149b137c3f3482382ba0af23f3c2d7054e0aa425683e900351f465db801c8f230d4c3fa8c1d02b2328414882b91a522a8c1cf83a114a631e439084f91bd21df43c9878f0f5a1f743cd80990012020c37987c10652202c4708745164e1e443f347c18c2607aa3d1c45709151846550892e803b16a41a98291003a23343fa82b90122234443488c7156e2bf41cc839f0742131430886ff097a11d42f2803f09f6039c498878d897a150c2368a4c8c23274c01a82f5016911d625e893106a623343fa8c1d02b20a4415c8d291546234443488c7156e20041cf83a108ea13e46f48a5d0f1e1d141948a430fba1a740f5447587320e7c1d0847514ba1eec521811f08da150a23ac399073e0e8414883530e8a11c423a869d0a86365c67644718f2a290c3d68d970132020c04086f30c320ca200ec39f07420a441a98a5318f21c8426f84f90b5200743fa8afd1546307469482b91942056452e87970efa02443d6853d0c22026400480830de6000c2388a428c2312bc4fa44718dfe174c3e087910c221d1423888de8b5325cc2c1c4bd12a9050660e8d2902b2295200eca5309be0e641ca8353003a05044a0892f12661e9417a893905ae0a9c1548cb90959007648e890111f21e9417a890d05ae0074211c40b0959050646d880514a613e41a9872118f20e7c1d084c505221e8c3a2879102820ca41058a5d0f2e290c3f288970d2e07ac32c814315ca32820a0c74507320e7c1d0829106a637a43fb87f115ce20dc2c1815d0cae08440a080c7000e00242d48b270f82208c3c687d1031e108a2d4c0630f3e1f043c585a9084505063da87b70f161f343ca8b27084605040c7458394ba1e5c3be87cb0fd6290c44b87b7164e1a5c06382730cb2001c0b08583031e06ea6f4c2911a520ae43be80810f6e031a3d1c8db100a294c27c83530e4231e41cf83a105221d143c887a30652082c3cb877d0fca07ac6f3c007001612623d1c39f0742021c06387b50f6e1e2c3e687a30f2a1df40058b2702ba34a4108818f0fee2b9c211c1bb0372108c0194de585c22a726f1c09505792a9e694820b154e1fc26f0c98705220d4c50782e50f4a281c6af88b7116a2b544018ab70e420c8c3a386370c1e07743458dcf189a282a6afca0f1abe261a6efc4f51bbb294c6edca95118d373604b82bc9b0b0a446a782b9012a031a599cbb71b923732489c2e505220d4c45b88b515aa1fcc4018a530e4234b460e8d4f057211540ac8095093e1e3c3c98777106e1ec43ee8567018e07ac194400d86260034599894b13563614489899a98471c3c287873b18461cfa6c2cd85133d37664d386931345375e4d2868f134d3756387873f0e7a19f45334dd38ada167a3bacdd1106e163414b87749ba3157c2ae8772966700341898b33142225846e8891313d537465db8dcc9b9f15b42b78a090d36282a57bc39915ed37366a18a0e892728343478a0a8923124424987729b9715bc2cf4db3829a0802599cdcb16652d566d9866d16a9372e5db8dc98972)))) (q (q (ReplayFast.packedGroup 6 0x274448984af012223dc4118cc1057a0d141a887410c6e36c2660c1b10d8e120c4e1482385220d3c41148f791f623da522c00d003a225446f886911ba2fc446c880311b61fd41cc8a4513aa1d7c17b8a2d154e0e644ea897712860a441cf83a1072a131424d8c7d198234441a882b91a8b039c2a18d338906279a688cd2905222a8c23e8d031b621b1c2a187bb04ba046452e83d30c7a0d1415c8c1d02b2365a660cd2905222a8c6398ca78a0636c263ec923072a1a4c7078a22954f28b42f389e6948b0e6414887550e1e143c17e84af095a1c240488a3185720aec1a281610e82165c4e549138bce270a44ac399072a0c4c3a2868b1856244c4bc89d50ebe2254516850d0a222e6c349804f1452288c38985750df623ac15482a7087a006a489cc2b0e8a1d543a889d105fa23de3498e0f13992256345875f0eaa28b45cd86931452288c38985750df60aa41538895080b28c421e81419c4e329a00ec141003a097e4fa8dc9141d00760a0825f001a1c6c3b4801d05be247c50784051406216e6ee8395043116a632f859c880b050412f800d0e361da400e82df076a101446c8ad514a6137c70244758f560262202c14104be003438d8769003a0b7c3a48745072a37bc6f9401d941e2644202801d1bbe27d2202ca0f13220d4c38d829108ea337c52988cd0fea0ae40488e0c8283097c20289371212257c4c382e5028213142d489eb1abe37841d0839f122505060a08d628b53126c17284c5154e0e8442d44059a9a336c25c8c7d04be101446c8ad514a613942d4440599b612e42028c7c803b29146e4801c880b003412f871b0ed20ed420245a99ada11d624d801d1b3e126c00e85a8880b126c1a987a505221d241ca801d08ea139452988cd0fea0ae404888f684bf003412f88db0fea2bf42028a11130e283c17286ff0b82177c2e985e5140e2824506856d0ce21d646aa4c1f8b46197646b8632880b097c32e84051b8a27d2202c8db15fa101470e47b985521bea202c2e50972101232ec25f11ba2fc4148800d183e35144c88a2f140638fc51087b905c2274c3ac8a2b0cba173c34982690d8e120c4f247b992e62504517849b11c21e1c46c880311b62ecc3fa82911a5219743ac89d307320d1c6d28cc1064a0c8c1db8c1d0572018405f80c302b206d40d4809916f2344232ec9731282247451788dd17e22364420880311b62ecc3b68a2b076a173c3498d331536210c70c87b9144e15642b2856309be138c3868a190f1e1e5c712876f112e19741a280c31b620e841924d338dda16aa3dcc8df10d2236442088db108638642678d330aca158c06180c10f72150a71fc99111b61fd40068e3f0eb2274c1a382e119d6307450c81571c8317ac2b686710b3d38fe48f800d0eda38d601a8e3385ea08641e280b69c33139c71a4d4b944e156c50c4d459a62307c66d825f11b62bf417286ff097a17042ef85d30bca30ac46d8afd11c21e1c3fa800d0a72045c10c82f50eda35144e683991a9535164ee856d0ce2167c0ab8b771c31307e12f88db15fa307c4c98a2f05ca351260fc313183d38ae1708d1e8a0711542814c1f8a1e12bc04e80a5095a307c38783e91c56006a12fc25f1c66284271ec47f0c7a1afa71dc2a71c7315f437d4e37854e29d2719c90b001a1d243a28395073227243ac8a0d0d2638cc5044e35817e133a704c4cf0892134a12fc25f1c1228ba719c2f51c1d38c614887f310820af404c8009018638b621a84d29c131d1400687490732274c3ac8a2b0d2628845cd8a27123e15d438686fb05520a9c704425f9afa003412f87690eca0bd44918749072a08644bc89230e8a1a2c3a483950fce383c16b851109ae135451186f919aa1a6c5144d0b8d3a342a0d0c0910576055c0b081a11435097e3a2874907320e54006825f12fe1d644c7869313160bd44778e0e9c4f045426e425f9afa1d241ca800d1c5a1ad43b68e271856097a681c47d1a0538be472825e9c4f0b942f286ff116e1fcc5cd82910e1e143c60f84bd095a12bc04882b905760d140b0874113ba11947134e2d9c5a003208fc11f0f2a1ef2716c749073212f470c4e2b999e0a9c26e86fb0afa1102714c19d05a9389e4ab89e11592389270cc9c30eb2278a639c29118e5342e0b085df1a1535f670c8d7c9c4b199c3a04c7386a231ca711ca430fbe07aa710c1590575387e33385a29c3b12e44c14e1b917a221c2d84e199b9231f2707c2d7188e0aa4704c417003537ae1aa872104160c8a6bfc3a1073e290a006cbb70019231632b88c4801b00344d48ce9922e267a18ec8cd118e208426784cd01860c742378ce90de51f464a5806a885310a4266400d8fa200346bf8deb130e26146ee839511de0b7c10c4deb9afe1f4400682e51bd6383c7044e1795aa294a707cddd1c1d38265db8a0e9bd735fc16f87071afe0b7c17287d1072a247c10c48a589ea22926bfc7d1001a35fc4c389851bba0e646f54d7f8fa200347048d7f176e358e5078d7d1ac6365270ac3530522384e15c80911b9f294c26f84ae9aff0e644e48aa10283283c6bf8a0f1ac60d4c60e815902ae0a4415c8d29141e1e9450389f9073e0e844af8909126e0c4c4658a530c6e11542788a5d0f2e290c3f288971b9e2a740a08d6b0cb21794708c6971571373e45b88d90dfe1d142e08dcf0b3d2a764018a9c9c13) (ReplayFast.packedGroup 6 0x2adc3a28801119a1fd43eb8399073e0e841a9829107c600f4020815d10461e4454a8095096e246c6bf877f0f3e047c3d9883f0f161f342a180c70066121c194869304d21af40ef818f03791e461ca84f514610f8e0d688d110d2232c4638ab70e8a0a441a988cd0fea13043c88aa7166600fc04b82bd02b2058425b83e3123635fa1f1c8471052124437983e309512cce3a2829106a61fd42608399073e0e8425b84f3923613cc4f14aa78e8a2a561ca8a31920627cc3498e0f13dd1e4627d879092cf24cc25b89309197256427a88ca92371a5c4f1479189f213d4687869713e506b61cf83a106a6294c63c872109f213d4272890112b224cc4f986530c9611f468789ed0d2e1d1446d88dd17661e445f888a70e121b1c2f681ad0b6227ba42dca8b166633aa10cc2610e36007400682190ed6126c1a9829110b637743a488db11b238ac3fa8ad514a6137c6ca84af05be024415e81610e1217dc4e5485b86a60a441d0839f073223e44a8892f05fa1c242e085f70be2272c4e681610ab221243cd8a31119a21ec3fa858d10972f1415e48498d423034593453d84d2194c36044c18042008c15e421984c2003429e821911b22b5452984e5120e38d210cc53d0e920e5471788490e8a1a5c3a4839f07422e6c00e82610a7a0bdc1da849b06a61bf442d88cd118e23443fa880110d2086446580df8f2a35fc42587df0982037c08f48cb80ea01c42a14219872a1394483821890b70c4c5298c79119613e42728653120a25746874849801a0074130853d0ebe246c500830f10b514f600e800d0ebe09841a9884911b6236446e87f517662b544018bf114a631e439084df09f22a5417b83530e42192c329863b0c6e294c27c84df18f20a445538d95064612bc04882bd036e06c44b386930a7a1b1a4b3c4df095e024415e815900461c244b38ca70d8d259e0ee868b0d3207ac3f2879712d637044b34aa7872a2a9a23ec07508f92a56148891912de0c3c257809110460ae415e8797036e06ac0b08897142e19645bc87090bda287a424c75f0e921d141ca82f71092239449f86931c1e24ea424c2f70e920e543a2875f076a1bf454a8b9b0d2e1a4c6158aa7119a231c46887f5100221a44248e0f12cd21261cf83a1072a126c1a98d7f0f361f7c4248cc109f6130406fc03d0522039c06f82bd19d70ca40ac81ea99831e6c424849b023e3304260c54309061302660cc2b1499329e2418d2313b92a9e6158cec952b1d143458749072a246c3f38e0f09ae0b5c50f86f90d3630845124a3186a6294c63c872109f2195c3c745038bda1c22130c2610a061ef66d189828a070984006801d13261d544bf839911de1d2428182fd0432045c29c450385220d1c1cc88d910060c9405d870f0a1e137425784ad07d602742208e3b10c1098600e800d0a0609843de89f691f70bf438447bd896e279a130c7550ea209843de88f7112b0e641a382e104da0edc3f1ca95102d1ef614889f3140224fc48c896f13a2225424784e107320d1c46c8ceb1086200c4208a170aae0c8c41884cd03ba2894213870d0cce18ca130c4c511f6236c46c88e110061e1c1308c7d11ed13ce521879509e61ef468142618fea0a444f9893f123227441cc834705c236941db82b9183a0c941918d2904c202040ac87e31b0923ee3a4839911ef33f44e2489b85520a9c44d45038522126c28188f7128624845028a3113aa0e641a382e10e92236c46c88e10fea200c3c38c1d057234a41918325076e056405f80c304c223ea518c50311ee248c71a800c91ef126c00e800d0eaa1d4447b88db11b223843fa8787154e28c463ec399148b0d1c6924a3189361d543a888d911b61fd44708787154e237c43488dd17e20a445d987f50eaa0bf438485c1146200d44e184830d8e1afc05a8637012231f415d82bd035a0d1452284df0e821c344e78b790c72345263ec5c102c206a42d88d1494630bf438489530d1e36e44e781610e1a00d44e18483016a024405282bd1b6a0d143a084df14612a9e4018291140224fc48c89d107320d1c17083b9076e0ae460e8325064634a408e82610102056447dc0990f4e1f743b78d6b03d523de5c9800d003a1d5447d8749072a0bf410c489597262742281c01d09360034262889511ee1d2446c88dd11be38ac5f8886913aa1d7c1878a2d100624844bb84c509360a445538c7d1aaa00d44f38483148a1afc28183511c0531f63848a2d12461a2c34786931452288c38985750bda1bec01a89e705520a9c522801b09be32b42564a45890628c62a18913823202da47bc895098a007424d8291001a1d543a8870f0a1e23dc3a388db11ba38ac43d87f517e2274448984af095a02441fa82fd0e1228c466082bd068a1d0431b85971b32272a47bc00d003a1d443aa850f0e1e131424d83130e9238ac4e8868f0d260bf44e789cd095e1c242f680a5013a2c6c66784dc912b0074006839507420e7c1cc889511b6237446f87f517e221a452282df11ee27543af8a2d154e31f46998291194e0d4415e80ef1a8934ce0d88d32994f3554490897712860a446538d4c9aab09a4699cd330d8d35364ea892112ee250c16f847d0d8e150c12e81b102320f4c1a282bd0122344601a80b8994f131424d84df194e12bc048882291ef0b7c1cc83a1072a0a443aa87510e1e143c47c8951125e)) (q (ReplayFast.packedGroup 6 0x6fc11a8272954f0a441a88dcc952b1c3454f83831175298631c858892372854487896519f506a600688f30351226e25d89c483530d2448d81a913a6254c65188b5156e1d243a283950d26273420b889b05ba068c526c53500d506a61cc87e30351246e51589d113c617a458548f3806a1f060988bae86930b9417089d283530d1c6a4414195e227ea006c00d003a0d243e081410ebe265c1cc834d133e25ec3a488db11b2238443d8bb315aa1e1c574872109be13d42728637133626744cc84ad095e0fd404e80a5149a23cc48d8a3113461c242fb81a9134123ce4a588f30b8217842ea89a1134615b42cf840b081a21b40b8804e949b137c25780a5013a12b41cc894b11e6267c345891b1462268c34d89a50e2628f4436857d189a18ac0fa8a60946317c4384491b85be14fe29f83b88353156470085ad035206ac1db491389f2194438f490b89f60d5c39148f7854e38a20a0c00d06921c6c3b5801d134e1f044cf897b1332179c241803511ee1d2446d88dd17662fc40a086bf0c96268418787090bda268c2d8830f030e02dc1e282da8283269c3a488d915aa267c4cc871b06261a2c3478693134a268c2ba830f096e266c38485ed195632c426f8713095e12b404e8cad1bea050247bc01d133e0d243e0800d0e361dac4d38999006a120c479839505ee23dc3a288df10d202dc16b80b5023204ac1548543149a02aa47bc01d072a0d243e0800d0e361dac4d388f30d26268c17b8e0e91df0d54468c6530e41232e58a864b171e2a1a1a4c01d001a26ac3e087550ea2269c4bd899704da0e644cf874911ba237c4708bf110d21e1c1a482df1332179c241803517121b1c31b868f134a1c34489854307760d2e26f8b9686930e643a488e10f0e23745f8897b04da252449588f1076e0ef41a58349023626642f3848317121b1c31b868b0d321a3c3498697134a268c521870d0aea18b452e88d70c9a268442dc5ed0b3d06262b281890b591f0600e89a9133e12f43e0484b87d6208e22c84108f8300744cc47bd905229740af8c4e8f232f442a1478b82ae370a35ec0bb0651098604884b2843315b430240618a1e12ba019c70d1c490076006801d006624244af898704322844030875f13920e6413089eb0e920b841a9829111b6236447087f515aa200c3c38d4f14a60c941dc84eb09fa04246f4426185c20e646ff40618066003400e82191422283413080610e9227ac1a9895f12120a4446d88d90fea2b544018a530e420c941918deb09d613f427f86370c76192c0ee89f90efa1e5c5058a070f6e1f942b7871314ae18cc21d81df02ae0af404a849f018e1bcc02e861782861f02279c2f70e11018624d835312be242449b82910e92236c46c8ad51006294c3908deb064a0c8c31b86510c76192c0728df90f261e5c0218a0b140e1e3c06184c70f561f9441a856f0de6050c0f5876f00c2158c50485ed0b3e055c7184261801a007401982190ed6283417b8261006600741ca800d0432284448584f3118e2adc3a286931c1e282227bc1611bc63742279c29106a6261c4f589371212257c1f2839f14a61c8427584fd09fe194c31d8d0f0d2e1d1446c88dd10062fc4202803513b6179c23d86c703620af404880b4880b1e5c3f283530522216a1f2c3530fe22b2c55b88d30e8a294c390869709fa13fc3298d0e87c7194435f4261803a003401982190ed60bdc5068a1106a6242c13088d915aa294c39084df0c76192c5058a07006a38cc2b78713095e12b437d809d054e32e2130c353130e0a443a289db0bce1c2427b8a0702c2192c39088cd10f61fd44258d988433261c18987550ea227241cc834705c21f8c555403380661ef401982610e3600740068313043237741f1898f0ebe0e2c3a4875f12fe261424d88ef128e0d4c14888db11b2347c3fa8ad510060b7c5298721064a0c8c26f86370176077425784ad0e12024405285f70dba0af44c4815716fe08bc4c6804f0e26116426e43e39bba1d24476894506a60a4446d88d90fea2b544018a5318f21c8419283231bd6137c27c863b0c961e4c3be87970f8e1edc3f283e3018e001c040816705790f8e02e81eb095e04e46fb4219803a00cc494894504c20d4c37e800d07420e7c1cc897f05ee1d7c4c787090432170452988cd119e231c3fa8bf1156e1d1434b86930f36262c3f487fb0bda0ba44c089891516120c325816304de1b2210cc98f07320e7c1d0892911da251438d831309be13e427d84e5130a086446c88dd15aa2fc439086530c76192c687847d0f2e26344c486970fda1c4c2b7826f0df61b1c15482a7197217046ad4219931e23bc3a28b9b0d161a4c4c6898b0e2615d437d82a9054e101400d403384c20074006821900660f8c3af8ddf1bba27141708d1f0e910f8e1a982910e92236c46c88df0fea2b5440188690982294c63c8721064a0c8c6f588cb09f213d4452863703ba1e4c4f987ab0c76192c4f889ed0e2615bc52b86330876077c0ab8e0683bf103c2d141ad963a294a019c39911ee1d7c01940df963a0ae2019c35305ee06b44688869119600cc2728967118e2adc3a28291119a1fd426088d110d220844008399073e0e8437e80df091e12dc70c86f3099a13cc48d83e50c2e01046738d7e81bf1d143fa8399073e0e844f98b9b0d2e037a019c967035a234443488cb118e) (q (ReplayFast.packedGroup 6 0x32045e8856b0e5e364c25788db012204043a282b90d162b2c46086ff0b821b8c37082250912013a2b5c73b15b619c44e544f787320e5425f851909ed12fe4ea84718ec632b2214c2850dcd06861728399072a0a441a2842908e2068457e86ff0bd2177c25f89d689ef1d5c6408bd10e862c0c261c0a5095d12fe4f387570a321d0c33889dc88e30b94490890115461d5c28c8acb0e86230433886ff0bbe2432214c8e5124e250c499892f0eae14643a18b03095e06c607d83d90db215520d0c8db0e8a0d141728399073e0e841ca853b0d6e068437f85e909ee1dfc42784be83430e541cc83450d6e236c3a28855062e0d3c1a882e5052222dc3f981a1036235fc68787a91c12125c24a80991c421dca0d8c2e50d3a11bc26884df19da00d42b587571af21d0c338891a834322dc3f98879072a0e641a286b711b61d141a7835105ca0e8414881b108e2342c21484c3034111c61a284708d6f27dc4e284c18eae32b2238c399098211c401a856b8f82275227bc69d13ce1d5c47f44c38eae1d0c5ce867113f5130629889e888f7063c13981ba88e31d5c5e88b951af110a625781b18a32141c5024143801a1efc004898f0362050a202c20906450f9653882b88287050c3a488d915aa294c27585311309082609c820903d5050e47689450a76050c3a4431d91e633920a1c3530522236c46c87f515aa200c529872111de0c8c19286510c9603943be87971bf21eb43e484c70de6050c0b381b79ada0af209dc13b02cd06c61cc88f312fd06a60ab8e0a80131efc00680090351024e40288db1b6100261a982911a8e2254049874911b623643fa8bb315aa200c2608a530e4223bc19183250ca2192c31d80e50d6e1df43cb878f063a1edc3f28d3f036213ac0db81eb1ac2017434c823b0de6031c004856b0b9e16c20dbc7f502b2050c15e849f0de506c644a8d3f01ca1adc3c78bb3052214ec0db8df90b9e1a4c0c481b0863b1fd4148835305722a2c0ac80e50982368a049cd47112a1adc04941ab8c961b22049cd47112a34fc0d58093118e2adc3a2869705220d4c46687f5098221ec1cf83a114860c740b085db0c9613dc2c5431d8356231c55b87450d26101444a81b68127231c55b87450d2e1a4c5cd88cf17e210141cf83a1112a0d4c0db85db0c9634fc049807500e61b22049c8cd10f6176c0b0858b0aba1bb46cc87f505220af426088c7104220044678bf11486024c3d48833063a35b42288e2c812721ec2ed81610b1615742af8d990fea0a4415e84c10fae290c3cf88291ba21f34049818f08e2010413484030d9210740de41ab880a0b7c1cf889506a60a44529872111de1944325863b1a7e36ac35b81ab09e236543cb878f0d2e1f943a288a7036e236c46c8bb3100606240f583290363030c263876f0ac61bca0d5c89506a61c8432586b71b5634fc31d865111de294c202839f074206c427f8d9f07ca1df43cb87b70fca1a5c3a288d91006236c5d982df112a0a4445381b7031207ac19480c7012a0af40d585b08363225435b8dab1a7e0b7c148853b1bf203bc07288a7036e1a4c3a288db11b21fd45d98803057a062419481b11c4506de16f8429176d06c60d88159036e1bf4148853b0d2e1d1446c88dd10062fc419486c703d611ec3f2884d098510a638487611a2910161cf83a1112a0d4c1488d3f1b561adc20288cd118e1fd44008821156e2a2c15c8d290e8a2e6c0ac869714861f7c0f5832901c2020452e8d970ee613bc69d84288d6f32ac4a8440586a61c8431d865114a623bc44a8dab1a7e0e7c14886b71a1e1df43cb86970f5a1f943a288db11b21fd44018a8b057210140ac8a9d09d602626d5ccab11f134fe655892e8d6f0e7c1d0829118e603943fb87f115ce200455b83290e8a1a4c34b86bb0d6e36ac0f587e50fc234fc0314dab82b204f40dd4d4786a60a4429d893f123225bc6e0874911b6236456a880314a61c846f58323064a351c1708db89a8f039422a8797112e1e4c3fa83530522328454582b90cb2056404086130eee351c6d58df89b830e646dcccab13a136d632586be9b630c8c30787469b471e3c3be87dd0f5a07ac02e8de909d635b269fc7cd005e34fa6cfc4ff09fa343a6cac4ef09e2343a6c2c5e519462ab40e04d6d818602fc04c4d638122357e09882f5016534ce2f489e28f7f00343df8d331a8a264a6aac22d0711353e28384ae97d3176c5f44b959a9e2e544ff4d4f8e1a2ebc39f850b120d34ce3df800d1a663514516889513a9353628f873e9a9312342aa4d458ea62eda699c7bf195600325f4c16117d134963b08dfc9a471c3401586670f021cea67ac74517361a4c50e4cab8ec22a823dfc00d0a7606a44c8898f195625fc67283990e920d1c14888db11b223843fa8afd10061e1c5bb82b914720c8c19283b902720824070810902ce04843df87c8975f33d428f8bae9a3f2dec681cb23173533f60178031127205840df4ced82c2363c15d4ceb80ea01cc3634ce793c212ec4f84cc1873e32e634c874695c719ec5714cb19b8e05844b14cad82620bd41eb4cab806a1f040064ca790f6162a54ac4bb13b900ae54a856f0cce00ac01685a2990300a401689030a3212d25e8c07900fa1e042aa4bc5897627ca5d7ccf5172e0e0461f4b978e1a32025c7c519095d2cce347874696171c3c5ac4aab8386) (ReplayFast.packedGroup 6 0x3c45d4ac9801e2b22459c00f1165299e0078a669503003c5404a69801e29a2027c00f009d298e0078a628cdb003c3364a65801e299270ec10501f20cfa70ac4650821383e22c843e9c1b1d5c39d4c99843a080262cc2df05b5006e007801a9157003c4554baf8d4616b2455c75b175d21be17983a51931009e0ad82930575004e17982da80230bec62c400f8026004400788ab10de0bf40134e0b8bfa2a3a455c00f0026004445541ad835a2a2a704c7150aea1ab46764e078cae0d7c3904e058be62c42701c35902c60afa6ffc26702be06ea6fbc69b0e8d37d61fb855d0b1937ce1ce8a5e9be31d54382410b82161d226f7c2f5162537a631b8a489bc709540d24de185ee2b0a62bc26d06ba315a6efc7211b9b2b5440c4dc9834a0b726e1c6930b6108d61208234826f04fc09b82b6846b08d41db4dc18ade387a6dcc4eb0e4536c613684830d8d35061ac8d40841b0d6415b820d076d36ae27a8a529b4b07f41a14da38f8e059a6cfc35d076d366e38887409b2f1a3c53e4d918d3a1e6a10cc5a50432168a6bdc6551b3235e6228871e91a30d8c4684d6d8e92133c1ca80bb067920361b4877d10192d2e3ac8b4a9a8f0f8421943678efa20341b34397872e369269fc3a10e9134a61de80e9076d345634b87449a17065c1d582da8a9f153c0584ced83fa18b2669c4a7057521be43984bb10dd30ae2ef816114e729cc37f48ab985622aa65ec55d0abe1dba260c161098132b6188870680531a4c62b40278052009c05a4ca986221c22640cca9057130ce3b08b04984719843154bfb812e2f9e20083fb14a92f8641b88c6973b04440994b9582c62f9a334c66b0cd2013a5b2c0a705912d0e1c28387009d2bb639e873b0b3e04145a14acb86ee0de4620804f08ca1cea54ec22915392af606784dc955f23343904a9d81ee0e4a542c33d043e0d0a11dc6bf15661bfa09ec23b027a07a2538c1790b3d29661ae82e102c2247a493cc49124721e445047bd890a1ef441e491f90f61fd448dc58b121f1bbc15b4907888e100a481c1790cd619a416382cb0202013a47fc18717f523e61b188e98cae1c82472c55f0526210a453c693114e1d12465c2f105a9229e34985c30ab2192c46d88d911ba21ec5d98ad517e22a1c2c48aaf162a232c38f872119d61b04109813708a208d40788a5d0f2e1fac3e4826f1492059244ac4df0959213e3af8df0909b12bc258810515d920ce66e8a849053158452c447b8dee1be466944718bbe1bfa015c143001a0c4c015871b08e20e2c3b18395006a11ea3f7c131017111ee1c582f502620f6c05c822502020e42238c47b07320e540a1800d0fde11c44e947ef87320e540a1800d097611c44e147a585ca1e92305c6a70b7d11ee015835307320e840a186b5001a14ec414834912a224bc4e988f90f4a272c4e18d650bd222dc45a8ad50fe6200c55b8a530e422a2c6948c730fde365431b860b02ae212423d4829828600343b1839519591f2e56a87f31c291efe14883531b21182e22a8797112e1d1430586588eeb174c37f402b8286003435b802a8e5f0fd425646b78eba2eda260c2bb097f2af4700406d881a2f8a016c3f504c100ae1cc839502860034015802d123e25d451789d30eae12fc260402d87320e54189806d005a25e44ea876302620bd41ed82250722040465e402d85ca0d143d28399005a1d5c5e889cb121e12fe1c084bf026230fc27bc4890aa900b63ab8bd105220b941a28399062619c4016851d0a16041439884bf138e0e24247821f045234844e685d30dfe22dc27b8843139e155c6cd863307d62d9225fcac9004e00a409882f5017100b614882e5073215ac3ab86710e761bd45e8802d0dfe17046198ac909122c7c0d8c3cd0aa900b63ab86710e761bd45e88345116e22d43f98ab7056e055c2d1802d159212242aa83cd17c21d12036c2e507320e5403687a5097e1d5c0d88cad139506c614882e507320e540d8856b8976270a27bc7f310860adc2b0815708f734844e641b18eae19c439e86f517a206c42e086ff116e1fcc15b81570b4600b435b406d87320e5425f86b5073e0e641a7806d05ca0a442c081610bbe1bfc45b88bd116a21e43f98ae715460aec67e809509421dd442187cb0fd6157c2ac847a80db1d5c5e8806c83631d5c338873d0dea1d0c6198c3f050a0f642a986ea80db0b9403686ff097617044ee875707320e54338873d0dea30cc35b89c280db1d5c18b834f06a20e641ca8291116e22d43f98841156e2a8c3a2806d09be142c1e489fb0ce206c21e4c48f099d06c64e389070d6d01b639f87430e1e1c3433889fb142a24e44b1848f0d3a3824687402b87320e540a1800d0056247c4ba8a2f13ea274c3ab8519095e01b45648489192501b63ab874303622c0a015c2e50732050c148800d062600ac474806d12ee25644a887570a32308c4ae83c90f4a258c2b586710e850f261728291068a0c5c3a1867112c605842ef8d7b034322dc37f402b85ca0e641ca8143001a06843d284f713ee256c48189c513da1d5c338802b0d6e0e041c18ac9187e22ec24486f70aaa0f241e682d5163e1b9c2dc82570d651ade3ab8743187e0a141ec85530dce1bac34585c1157113de17287a507320e540a18291001a0c4c27b856b124627543b1813105ea0f6c11283910a361f9a2b5c7570a32))))) (q (q (q (ReplayFast.packedGroup 6 0x3b0e1f7843e9d8318ec4d24ebf819e0d0275ec9a1114e26aa75dc7dd0f1d3ae613c86e69d6f061c4a34eb5808a1b8c3708285091230fc56487429d6700344ca4eb1914e269a757c21b05113ab6022854d025e320c3734eab823611f2754c74b167a39ea753c1a30b7d3a9642188d90e9d3a8e5d88c1a9d431a6c4d24e9f84520cea74ecb3d1725332e2ad8cca97c32f8438f4e9b936e05844be452f809214ba74cc4b713bd3a5e2e385c313c53a562ac85ab0b92170c4c748a5914a27ac27589f89d27065c16a4e9182020e4a747c6370c5632ca733c25700d500ae157802a8013069c0044b718b8e2dc200ec2af003933363048ccc972b19145ca452985520b5a292c525009614a23dec0750f7900ae0d3802a9cb317647334143855e050a6b3c0311acd30ae1728c2a823f01c408f4d839222360a72bc55b1cad35061708d4080db19cc0364c2189ae3082462c5c911891dc62ad87709c5f1aac7174e558e22396270ac57d1ca9342e1798d0a920f0f8448346178416185a6d9c24f1b6516562ca8e149933052464c406b808a01aa746c99103362882745c09d011d2c360228b0c993b0dbc64e4e898e1e1bea743c2ab0df539f64858d0e9ce30a5404c40479972011a731c29d05de0b62640c01701ad29ae2f38a6a98330d4c6404bd58bf632a25e8c0a7060a0b2a5e7c3530e412f1e109820f03752b360c38acc96e315645b84acb829205fa54cc3750e8125e605384b292eb07fc3164971814e0b324b6c35d14b22aba3fcc87d0ff125a60c982d4923721e43f9891a92cb0ee41df823704e1256e35187470482251a474c35511d1255e5d98c1892a717f43844045979e01124a7c20f04e1252e1ce8748928f15642d647d1853a232a3c0c2f114610766320855b16fe162c1a28157058d01f6173847080f7193c3c740798d1e2a64624407787de1062033c6610e7501164ba804517a9011e34c86c6808b255c565895b008e253c022829112961e04730406581d60ee2022c953008e253c02288db17250116565895b12a62f3c4ba8bc7008a25e4023894f069a01e403b87f515fa019437f80b90bd20be44a3406581220ae4053894a808f019c4ba806512a61d1446c88dd15aa2fc45e8875d12e201144bc804718061c544b6863b1492252c17887090b821b04136894703b217ec738406780ca2f1c3a28e6311b501965e8804512f21a2c73e871512da1a3c34d897112d21d744ba807b0f022b2c4ad84af1596256c0338065014e3a1c3e8407b80fa01ec31b86410dca17ac4b24e87808a25e44a98bc714922334731cafd1aca398c4a3495380ee1f044a94e85802a035a741c361175713fc3914acb979e2eac4ba426584ca2b2a679c2d719e60b6a740c5ed0e09312e1798c4a9cff0e6c35187469ce3259473889689cf70d34390404597a21d4c3ab804512e92f661cc8a96970f09b41df40458eb6254c02380450732253c0edc711180507562f28ba0808b39ec4b2875b12a625c4023807b00ee019c022874911b62ecc57e8bd905be0b9c1718947129605e40ed8b87053a0b1c0ea85c112d21ac4395873506ea061c6d98b790c5a25b273dc9710eb6254c73d896d0e1a175c5e386ff116a2adc3a48399129e39f615280470df539ee2eb8b9b11b62bf45e386fe9cf30fc420c4e7784220eda35dc6370d761d041a283b69ceb0b740e682d6808f1e040234e7381aa0d02737c6410b15302e32a871e902b1be42c8c2f305ad011e4ab859112ea011c25d895b095a12bc04e83ed1cca15cc40a4bb989d61c7a2c8c781008e16444ad84ad07da10443c0859112b612b41f6856d083116462c88c0b12e21d745dc4c0b977a259473789570aae17641ff858910ee2adc6054e718ea6229c4bc47718bb21dc2605cc0b0e8939be5de89650c7225b42ba8969181639b63c188b09cd717345c54bbd8ada15c420c496181aa13722c8c7810dea1c0c5e88961177a15b42b785f70b22164c4b4896d12e21cec4ab84ad12f2256c734cc3909ea228456a8bdc9ccf120c1ff86bf124616225decbd112c21e040238e65095a2ef25b8c4f516e139961f684109c2b0fb470a4e6380f201dc17c80b685371de414d4e61814e12ba72fc58d0dde0aea72ec3ef0c55396e14386e29cb30dd414f833a9caf18e430d4823947a208a6f1c2d91bc60b5a72ac71503fe18ca728c2cb058e0404728437386e20dcc0274e53854215cc16582c70b3e168408084651ca308b40274e4f943e39362f189de997308dc65c4abf8bea2afa725c71f0e4619441ab878e8ee318e43b84e498ae6168a723c467020a013a68cc4951a31391614f8b649c8738d4388851f187e2c0c71fc3770e7938d6388873f0e760de45814e338e1a19b41c3873e9c6321ec3fa890f0b1938be2f98e2d833216fa715c655170538a63ac82870dd5389615082a30035388e01280230b1d388602188990cb1387e2c2890e959709ac52f400f801e2b2a419c00f10652d0e0078b4295c7003c5714669801e19a25cbc00f172d33ee0078cfa9207003c4814aed801e2bb2426c00f109937560078dd48fcf003c3f34b55801e2d5266cc00f19b134d60078d3499af003c66b4c51801e314266ac00f19a930860078c209883003c6204681801e1a0261fc00f187d2c2e0078b0a9907003c6414b03801e2c0a56dc00f15b52d660078b589177) (ReplayFast.packedGroup 6 0xb7c17c8bff1ee13e6e08b83b304aa398a7cccbb515753e5e4dd863b137933c614883470649332e2b08cf11bed2a967b98aa5028626c44dd89af137226f473489b4954b269c4d18999133e2694734899a88bf2a9447a433388be1c5c0b68f3d01aa0ccc6654f758ed21b9c2ff4ccb8e2e332a22fcf75022e117c3878f3d01ea01827cac30d0c013e4e14e82ca9d373a6c4ca4ea19d42268a7c8c9dd1f1f12f4503445f9e2e117a592c75f1541117e7ba8117072a0ecc12a845f0a621dac5db85c1164a3e3c79e4b2587ea1bdc16c82df1649117e08b83b304960964298845f0dce1da42f88b2e9f1f03d42574f8d94521a6c511445f88be122a7c5c181045d3e2638b873a9997006c1f686fa964b2c943a488db15fa1bfc6654b4d853a2d327c2c7590dcd03d604480f494c3286c5148a6114593e0665987209eef28844538a2a871f012c026838e9eeb0fa4209416d82da3d5e08b8f51875e01aa793c9cb06ba26820b6cf57022e01ac1288259161a05b42b98599189a3c9a0b6c16d0afa1c4c7bf4f27802a3e0475ec6f51eed05b67a8844100d23d5c00c801507ea1044025804d08be035c79e86f51eea3e141ca81570e1e30942e08531095e3e242fe816d03a21c1c3b58ebd0e92236c46c887b15aa16344db8a17142a3c9c50d4f89814e06127c2c70f049609642ff86e70a620eac3b44f81895e03d479e4f518af2110412a80691eae006400a83f50822012c026845f1eea035c79e85311ea217d454981849ef332cc7c08a1a9ea31c3c0a58157072a17047bc860702da1d2446d88d910f62b547a88cb30b1e1c844db835313413de612582590be61b9c0c2876907863d8a7abcf791eae15cc2cc8f851f0f045c0354f85855609547c1c1f902a93e06514863914593dfe12c82510c593df64c889bf001226a27bdc7630dcd3de600c8413081e15cc2cc804b08b23dd608b806b161a3dd41288f778dee05527bac01501ae137207ac0f501ad3dce00689c09ee300344df4f6f8ebe1c1a59ac291166902ae05a80b701f602aa7b6c5610b593dae3878f6995921d027b3cef91ecb0bac1634f539ea627b2665ca271432332c5174f6386022d926f6cded144d3d8650a869b14253d7e18382c69ebb15e437d4c25984a28542b08a129eb728a47798a229eb30a041174b23964616227abc01908253d564538a089ea713d45034f51945a28bc5148d1f14353d3e22f840e9e9b11346fc4f4b819e04041a04ebf86e63afa7a4c511095d18c651184eb13f918be31886f50c5d3d1e025804d0721335e38a8cd69a9b058417081be91771d6c6a688ba89ef1d8c27b4f4588be118c2aa4f4387560f6a7a0c2f507a93cfe1c286790e793cf622084dc9b17143c6ea873b0cce362c5714f3b8dce1b84123821b0bf20a2277ec04f1df23bf279cc3f511293cde71286fa9e6b1be41654f33946e029c257846318822d0c798c175059d3aae75583bc9e5f15b42f785be9a0b02fc6824f2d85523caa62bc63b18ad249e5f48639124d3cae153801a9e530bd416d4f2786a631ba792c19705b93c8e0cb82da9e43151c2564f1f887a3b4a78ec41700353c6e17c8f19806a02c278bc3ad1e2b0eac0354f13874a0cf2788c19b05e60b62787c24b0dcd3c361d68b0d053a0bac16c4f0b8dd21b8411382889e131f1c3c94f07887a3b1a782c04f1e0710342564f019d9612ba431c8630a853876124828a81f31d5407c830f07a903e6233872d044e013c07c8e1d067a091c155828b0cc2080a77fc30d07aa0f5c14080ff009d364634f8d909c5317cc7144efd81460b2277dc19b05b13be61be837b009d3bde46d87489deb0edc583cb07056d31fe38a837718fd3bce34d878316f13bc63aa8cfa9c971cfc39d867716852b96578855915c9365645b88b515aa2adc6608a971a2a0e844778d950f36392a0fdc1fb00d5044e1a0811301b13bbe1b6836b009d3bb63a08eeb86f20ddc0274ee98e7e1cec1bc8ae29dcf10ac52f4e438eae390a73bc2171ced3b9606c804f02260ddc0f9833a9dc71aa40354ee19dc226242e98a129dc317142ef898a9c8f286c2ef8992808b01147234e51808a3942721c0451c8538d60228e349ca7011472948ab808a22aa007c045001d20ce0228832968701145a14a4d808a2932571c04515c519a60228668972f01145cb4cfb808a33ea481c04512052bb60228aec909b01144264dd5808a375266cc04519b134d60228d3499af011466b4c51808a314266ac04519a931060228c408d0301143404c43808a310a61fc045187d2c2e0228b0a990701146414b03808a2c0a56dc04515b52d660228b589177011445d4ac9808a2b22459c0451165299e0228a66950301145404a7b808a29ea027c045009d298e0228a628cdb01143364a65808a299276fc5c502c62a1c10b82b69dbb15642e285889db70114288850d009d3b660538ed781fe12ba737c55b1cdd3b5617c82d69da71c4c3154685808a310434245a1808a05e453885a108ca39421b9c04506e53b46116822b059d321e3868c86997f028c1808cbe9d9f1ea43dd4ecd808a19b43164c85822e3212765c0450a2e146c0274ec98a1a1372539c5d714e53b1e319862b04a60802762c62b0c6215f412882009c670114719873a96ab01143aa8b549d7b0c3464789a3192a269c3838c6d0eaa3af264ac30d1929)) (q (ReplayFast.packedGroup 6 0x6a146c71709ba0cc4319419185563182007cfb3199a0a34046871701ae110426e8e271fea3f142098741001e0cc436886dd00d6064412d4ff5811a1c5c2208e27199a0aac06b8ff503f30cec0fc806a9feb3ecc7e28fc1009a2e440468717088213740678e27199a035c1c9806b03223ca27e2c28d0822180a7d9c411051a17fa743c8230e8933360468871888221b64b0801a90d7006c15686fa88231044046871710c315d460144119f66023438b8ccd1096389c2e08b910be625844308411009a06147dd486187ea21cc436886b10e221842ad816105ca1fe42c64ccd9f66023438b8f3d01aa33342bc8e86999b0fd46664fbb855615e4358819f00d53ece04687170b263cf406a8fbb0df53ea64118bb09f473f144c94f83a03227ca795c88d0c39347e1ae8c6e98c307fc1a14b91811a1c5c06b829f1722347c23184ab1db60dcc6308f769da7272c32089ce9a3f39845c84ccd90e221cc4358d1f115d30262c986fa97230a3420948cb97223332358cf8300d50a367d1808c83bf1ac4769408d83be023406b828d0a6210642f885f51096104402584631196215c80e84af199e1c4c006900d201e26dc4be8995135a1a3c49348cb90961044025846310ae12bc0508537003601ac0cf88ca90af1bdc604438f914e26da146c41303bf164c146870f03be143c37d84af01163caa0efc28d0e1e16642c981df16c63dc40258c091d110a3604685f70b32164c1c7840d051a12ac7d485070bee137c2fd88570e263eca7d4cff506063ea27fac5071f490a361c7808d0bf617dc2c980d71fea0a3480b84af07161bdc80ec2f705ad0e2e2208cce851b02342c985f70bf60e3c7fa88570dee1664206838b01ae12bc052809d05fa0b74027801b11ee053414650178e26215a7fac08d01ae2baa7cfc7131fe50e3e04685ed0bee16642c980d703be3fd41c785f70bf617b47cf438fa03a1bdc2cc838f060640521c7c38f202d40767b88b630b26012c60486faa037284c4c589cd15e2268a25fc161097e2bc2146c28d045d406651684f51419405e18482c6981313747138c089d3b3a745744b3d95d22cf43a54fab8e463eac4ca8b7313593fae7d58feb132936f65c98dbd0e8939d63a58996811b023473a85eb0831405614e82d6a02726bc1cc89c2a0231d247e3869b1b251b0631d86c09ceb14dc06b90110c0a3cb473a501181ae402e805806aa01f26f40a189a6a01b26ec0a189a49d833b044d3500b988e068c00d900985520b72803c00d136940164e089b509ea26c26c9c9b9073227325becd9316f9400e38990019e5a1bea7ffc4c3009d3ff60528f0083e307c47fdc277045d36f66de89d09ff30a7417682c69fef00347e68f7c872308941c84ff58e263dc47f9c62b0d633fa43584ff181ee302242bc6fb054e0aa442b814310d93fbe191810d018d084636382110d7d2e1e4e68b8713153fb61948325047a07aa7f5c35d13590f961f286fe9fb727b47ed89f69fd318ac12986329fcf05ac0aa4fe580d21ac27f1c64b179d3f860ba82c69fbf229c4e84fdd979e267a7edc9f3114e27ba7aaca071eaa28327ecc35306513f5e2be81fb18993f5666784ae9fa3339455c4fcf976a1d2a764c09f0035333e07a84dc882b1c3c79e806101eb045407a408d811a1054387884b0822104c26e804b199e0224030408d8a6202325b3c6ab04fe3dea0bfc1a305b9023606b8fd110961044209804b1d92333c08a8089011a05fc792806a82ff0054026817f1f9e2d9c1668301071d3f4606b8fd10dee3b527e9c6f71ce93f4620984d71cc23f3e00689bf1f9b26bc25e89b49f9726dc1cc89ca9f9327041cc89d49f8f26ec1cc89ce9f8b05844d544158a1e1052411c8230d261a3c50e4823943e1a6c51243ed8bee104206bc0d710461c5c1f68c029f8707dc3194fc18bf210427dfc6fb1f7b0ab47ddc2ab0035208e06b8fa310453dde14f8f769f7326fc52989a881af0fa406b4b598eaa2d627dbc4b7135d3ec625b8a0e9f4f279c78ac4bd1421035e7d380d71f62143c76d811709ae16642c9806b04a2092c1178f371e2a0e2a7cbcfb51f2e1c7a7daca53134e2f744d24fb38bf617b400689bb138226d44dc89bd135e3ecc5ee4f9385da3e4a7d9cc5518713ec65b180d69ecf0a747b34faf9362050c4cd4c57932228ac4d48c5713a53eb61778f929f570d4c1a689969f533be41674fa781ae118c6c04f0f84b23c3a7d2c76b16113e163b58cac9047035c231841086670a147c240d7822e035c389882306653dde1b982cc86673e1c19980d704b2212c389862f066a1372411c5931efe01aa199c0d70e260ccc2c98f7f1f0d0cce7c380d70e26096441183329d8b28647bb8a2e866709646718ec481af0ccc06b8fa38b2630527d0cbb51bed258638b896097933be41518bc890670a741758833058d024e6fb89b905220d4c0498bce9f3f14c455240d79e2e035a7b8c45907d6103a079c9b90d2626f206bc1170666164c22080f30e1e1d0426e80f70f72035a1d9cce50dfd05b64df89a905220c92079c117076605b4125825106661664079840b081a006c25780a1013e0e2c117804e81e7045c1d9833301e617dc2f685fb1ee13e764e0814313553dc612a853115262a92079cf9b022e0ecc22082551ee20b6437b82a909ba035c07a80f301653dc629883950b82) (q (ReplayFast.packedGroup 6 0x2eec51b4241a056279c4ef8d7d0b823afc4cc824113b6164445b88b515aa35e455b88f918f211a22c8c9990dfe0b7c1718b13138511a647e89550f1e24c459387450e921a8c1ca879b073a270c15285908483277c2ac85c108d2090437f88b710f23fd65dd8e148483266417189c3054a0e9477782409d7f322476d83350cc60dce00784ac866b3b6c38990231d7e013c19a8ff506e6003a824c2f3050e1d8c09883daa08f056c7f64e7d91d239f2234c48908d141165ca8a3f11f13ece4fa89e51ce712dc7d94c898cca32220b5c1f70e2639cc0b58872a087212c2594fd79fae01aa783c713003215ec7834fd78d523f5a5cfc7130af610f45cf8cd4a08326d4529899e974f2e9c0b5801aa07f12ec4cd416b82d607d4117503d861604c41ee4fe7872a0d0a75fc29f1d7e013a75bcda71fce1a2c75b4c8986e20a0c0fb8175045d0dce38b829f06e63222459c8b313a540c641e90309e3f3144439857b1e3d40ee38980d5055a0d0c81cc537206f07f40354c518afa0aac62850358216150a6f9c39b1be540ce1d383a900d540c652184870236150a817c8c5147e381a815c0930c0540a66f78994a0470a7c1b982409ed701c403983bc9d5b3dac2c6494796861d02120c713048120ee41d84868a131aa413f83a71d5a0f62120c33d0676033c284423784721d1c11b8241037511a6331800f08d1062e0c586a3128d3b7622a85888a1307dc02744698cc610ec284846880cb23043c388b715aa0d8403287229af32b5443c86551af23b722d7c0310b5d4036389850b0eae019a7e0c43b08d12eae1b28baa981713e46054bbb8b820fd45dd800e959708745654df39d0637ca0ecc87915aa07627dac1611cdd3dae25382be89af05cc6f140938b82024c38984d7199b28845138ccd18bd135e04985971eba135c2564f0d9e1a0b5a585c9b90d3626ea537c56b1389077e05084b28127165c0498b0b0cce15bc2d181df1f8a29bc0b781771d8e299c21d873b1ed614c43b64b0b83be17045858e87199b333446d4e0d93621d2c4e24b0b8126165c7068b0b0eb63dfe1468e758a1e12b269bca25141634dc35f4e0d83be024c298876d1b160a326eace75132929be0ef86049207224446e41dfa046024c0ef8fc5116617e42cb85c1120600344df89b9137633946ab49038ce215bc2d1900d0e7637541148a6683bf19c42858e0c8127165c7e0902901260a74176890281273ed48148fc10ade28840498a2b0d263f144df8a2f0b2e26a40ef82df05e6274c3a58a6f11b1077e7da89a91f8215bc7e289bf145e024c81588d915aa2f3c31b81df0a6e01ac7bf88f7205b14a400d502b9f6a28840498bbf14553f067da80931f8133365d98ccc9f6b408c7da490382f215bc48185a2a053024c302502581460b3a80fc9af097626c27dacfb50126165c2b786fb0a620a9c154801b051a077c65a866894df1fcc56a8bcf151618dc5374fb59f6a279c2988f149f6b3f140498597204a14c4743828d11b212b456a84df1f69024e80f8093204315bc6024ff581523fd280fcfc50bf240847e285f9203d409e1a982910645407e80f90258a623f32049c0930bf20bbc14e8c050ae6378a811cbbd1809165e2cb800e812717047e285f90126288c5178a29132626ac1728d568127024c810d01f137d024e0498995203f14c40065019917a221c55d409381261bfc172853119b5024e45b88bd116a2bf456a8887156e4064049901f1576263280fc02b0e91406645e8887203226e2049c98b143a00ac049501d9576269280ccabb1375405e7779010991332241a0422186d6088419d4fc19456289c5cd88dd17e23f0261ccbf1187140461528f12a01b15bc2fc86d111ae31327fdc2ab14e939ce1568e7283bf10f40ef4ff59db612ca7e2cbbd18053f0651089e5145628bc5138c391f6714c45074f5d8a620a3277ec3011df93a7e74f817c8f3b0e9c3ce4d7d8a6235f21b1c3630e45389e4ef84bd1411385628384ac9a871a8c2d5452f809a14ba666ca211576289a630c9d306ba26a262ec9bf167a274a604c9eb0906275a5e2c55307b12e4625d89e68663278425e8a0a81af2f144f1408d93be12ec4f7400f87d2003c06b808d08c6103c26c84d71db62e441988a8497230aac0f98342801f0fa400744139ef2104c5164a618a6e01aa209ca2913ce27dc50d8413142121c625b8a0c90db21b466489a490db33246cc898c8f3b09fc1ec41f98e2607e2146c28d0f39136e80887448827156c3478e5888230dac0f78ffa87db065c12d428d8972350a0fcce271fd201aa007c1f9051a003c046871701ae11044b084dd065e0fb439d87010df6006c0a882d487db023438b81f9051a110426e832f068a21c47ae83f50b820fb46048c2510461d1446d88d910f62b547c08a6087db0a340468b91001e07e438b844109ba033c1f6804d164a0e4a0fcc28d011a035c38b84411c4e21c415581f8851b035c04684db10da212c06b808d09b60cc45fc400f801e023406b84db0822104c146441181ae023400784db0822104e314886c8823003c2088c5d01ae023426d841298bb035c046800f18ba136e38b8e1509b60642314c6f90e2e136c3144c5d9f8a3f0422c886c8dbb0aac62e428d851a116438b828d09b60644198834303ee013c080808f811e006a209c71703be136c19e8331855a) (ReplayFast.packedGroup 6 0x3ec6411874c9f3310f47cf4eb18b46003c2cf4203950a080a132c48304c90b5615282d484cb09943634b99854a2e626bec9a313423ac44d5452f8a5e35f2628c7490e8a0e543458c509e7f17ec5384f339fbe272a2d4c56f0b511f460c387d098630be479146e98dd2036e61886e2802b005406d4ce3802a338a725c53b003903e607c8c9a997f0df465f4d47860a3cca0fcc43d03f134d66a38d3496d31d5c79f8c3f1c9522ee3ad88bb16d22b223dece230f793b962ef896c989f388c62740db9dca036a671c2a91bc51ce61758ce281f31ce407c4cbf809232fa7c9c5c512b500261578008831717240c5438b89560e2a7c7cf1b01653ad63b18eb498330a4460c45ff85de17fa20ac049082907e62bd81f89f131c547e143338cf20cca7a5c2911fb1019e38680669d9b1c5c7a5468588ce1a12707c70d1d99362e0d1806a99af15f466b4c218ae630825acc70f16b11b7638a86dc83231c540c84b4d85d62d326a3c70f1b152a663888a98888f111c6a3406d8ada01b2691c75b1a450cbe1978ff0845b0fac7074045845a01127bfc07100e60efa6e5c6671b953dd613883ba9eab02047f64e358ade199c2ce8e350b3d3d4e50989ef1cb3282450f8a1d1cb2277a697c3990e9634bc6784e598c72396278fc2251e1b122c3754eed82f23fe276ec7132041394e0b98e529d6f09643594e8b84461baa739c7db115138d67b88c999fd232643194e3393aa28b46d38fcf116137a67aa8a10987317544c446d7934225ec624899680f318e403c44138dae3e0c20988a71ea51b5e7bc84130e3e1b5c4678a1713ba281c61c8a149b4f1a4c5164da18d26285a6bec4670d1133162b98cc496e3115c24646d7914e1b5c4f18b7114190e3e1c789bc9a131fc45784ce3853a3c32614c00d1851334614e8de2999f12dc5084ccd8d362782650c69b13e13226111822907b1308633e81710b452f260bc8f92951b0edc1dc823302122a325ddc4511db92ed610e8a56974f15846684b9f821e02da5a5c2e519412bee0638afb04e12af666784b292d3207c6fb496199ee346a459cbb5116122560528d4e90eb19b43a04873939a0b8c4d145ff853a398c16b8537161905ae7688eda812705ac04985fe8db703ec07e82c88daf27cc45389f68d97020c04c46b1848e1b9a26cc1171b4111a61488836882b320c3548ce286e73bbc1d383d883bf21e43f98d09108505ae0b581df08d2143c1b98415095911a67d9809303be05ac2348c250e1e13647ae850f15b6405426d44d99eba0dce2878e350dae0dca0efc16b0e1e024c2e08661001e077c5108a1913ca156426c89bf0d621b2c46d88d91766200c36d89a91ce627d456d874113a630f439d84b3073233c436881010176013c5cf8da710e60aa474546db8cc2003c38789471c661b6c7e046cb89b21b2a358c50f0d611366330800f09b221d47e086db1f1121d633084d90e1e3bb2365c9bf172622ca26cc70f14ce135426c837703ee3f0c37c83408d6327d42858fb089330e541cc849913a5077e0ef816a8b230bcc2c8902c83bf198400781de8a2326d4148899e89332b241798b4a866b1634229865a83bf40347bf416b8b8205ac0ef8ccc848303ac4b241f59f321d120efc16b0a62389c2e0853103be236c5d98abb0661077e3a2869b066105ae120816b137e21d450785c1205627945178a21012628642ac884912e6250448e8d7d09361c4c30484c5066a1ac446d88d910f62ecc56a88030a222eec71588e912161e5c3be87e5093226a425981df0152333c5cf843b009e320c43981f50afa0a8475b44998f6e0a4459a90270de6021c063849900ba002c0f546b18e922e4c1ca89d305e61f9a2c8c2a712d1144643c8ad51c5639f219ac9bf0b82137c76d850d0a223a74332828313a60cd446d88d917662b545cf8fb902ea2f245d343358cca1c4c3a287490d160e546d382f30a5221cc2bd843d19a905ae2e08d7d048228840498a190ab2164446d8bb320461c4c0b5903b10e61b2c44a416b82d61aa47c3416ba056024c6be8241145e164446c8ad50b82288450c855911b62ecc43d902302d621d435888730a6e2584035843b091640cc13e833513a63dd46f489a882d7137c76d87230cca0a0c1a2816a8b2309046be871301261d143a4868b072a225406a82ad150a164244acc510e263c7c4398665190610f476d8abc90eb40ac1208a21012628642ac8d7d191226fc43a88db10f63fd243ac74917260e5482489d28483024c120846993ba14c47c742419afa090443a8c2111b6236443d8ad5097a14c45088a090ab22eec23488952081308629888750e8a1d241ca868b048235f481584bd1f9a2e4c4e4830b05ae1f9c37c8c209d7f26545c9899690eb09042e08c891d7e21d446d8afd0dfe12f416f899f05c62c4c4e446cb83221b2c0698fd68d6315f40ff82ab189a18dc543853702ae2c3435850238e2610f45cf80cf0a22137243acc8904821d143a4868b072a314438984bd207621d42bd843d207218d275fcd7d1d7e40aa2c8cedb0b2132266be80930a0e16462568713001e212c55e8c82866b322419a42419afa40ac2e082410b22266481188db15fa1bfc17185371386412e685806aa0471d241ca90130a6e01ac0cb8f28a02b236c43d8bbb095916464ef855908d2236c3a4839520260bfc80a446990f6)))) (q (q (ReplayFast.packedGroup 6 0x10fa722c303158516b674b85ac82270a7c1ba87110612391416382c9182a028c04d8113043a013c868873d08ce1cfa089c29f06ea1c4408950d186120dd43a98755053e0b1c595810f03a600d2089c1131ca935b655b88211ad9433e3258c62a19b2cac0878e63039e00d2865c9dd0c722782632cc6513d9359e2ef8fb4901b00ac3a3421785760adc076821710192ebe3778293052a1ddc6b38baf0f3d2b46568800c983f199c2b78c1ea153428453290a895cb0a4457250c982c22aba863c0a5025a02c2862c04903ee383a648c7591921430e18890c1995a1c242fe876a867f12c423184ae86730cfc37b83388b430a742d050bf8dd242fc78540db96be093435580da8fa30e543e8500986121b6e05380b4821f0c2414e8bcd05ae043c36d4ad9882e066c8048c47003514b656c86fe820b0114082857b0b46167c23183eb001e013c296821f0e1a18ca84bc40b096601142d14cc597da33145f7801b0816425c2114ed98b2e38520b5ced902d628dc73084630a5528fe38f8a3f1b312abe48f8aaea17f122c0268288a17b012429550bb936e27045bf89baa17327ec502864113fd42de2448fd6a16b32d402750b393aa13ac4e24b5f849a2d7a7e0c1171f8142c66d387449d232a14748833ca15f42ac65450ad937a26dc45889b8a15732b43a987550e0217d45978cb51cea2e7429c8bcd022e073c16d41f3855607ca7f0cfe1009d01ee326807aa1531cfc3378c3e878b2f341e282d6a14f05ec02750a582c2176c325891ea14728345df8a08914b22945028a1109c227da850c7110e7a1cec1bb8c3ea13f1dbc1ad878e8e0b17d4382509d8ada2c441d68a7a905328ac5108829144d3cc677c8f31009d426e37b8efa972b21e4737815b172a2b542ad8c1b16fe2eec158836510861e4c68c8df89db302a41848ed901714266144824704960cea60cc9bf183226a284bc56f0cd2168c0bd81731d8e116c0274f078e1e0e2a5dacbb51e0d42560498597095a104a849c56d0df5424650684bd13c532be84089f49647156c31c8b23173519963328caf0dc5423e0bd859ea11b031c7f64a718bde29c2845c6470c921e4a30fc88d0c3d422606381390651421e06383289d5715e45ad4d299a523aaa842c29d20c53cbe0cd8f2ea0fb41f44e750838bc617944c0507fa0aa28ac50b85dd13c5415683f905513c942064f283ff1431291e4f58a47140d41fe2eb9056a0fb270c3b889ca8f8b2a040bb804e82cb1f140b2507b9c7a099283cc5750bea38b2791c2df1e46339283bca090ba2276a83ad05d13be41ce2ee8a12a0e312ec4d7506f930641b61a387a49c9f11a445a4c09981227ca580c73f16021cea64fcc9f1c9d41ae77086fea0d32524658894487db09f41f64e4994362c64511408b8116006a5d3ca29145a2e9c5114ac782e63922483cac70dfd209e4838827088d419e514855b1435419661e8740a0c70bbc16b506193860b8c4cc505f8ae605c42cf505d8b8a17444ee4e4d8b96393282dcae3009e1d04114859e9aab029c167439187ae0e441ed4b019602355282cca1b135630ac4c950578bc6277282ac5d914313f767ee89b490d715b42058ffb10d530060928c00a0a7289c50c8641145d3e2e2ee85df130106660cc8f2e9eef04741dc4371853e3ddc1b8821d068108161028f8aa0a305841a3904f85223bd276bc13301f63b5a0b5ce61014e0c240b58309146e003c384501ba03626e22cac595001d38b63568e2ca09b1d4c38150418bea32a236dc6db0265305638b8413182a15dc2bc85752082034c08b82aca083305437c8e58855b01a400d82ad04052db65b6806a8f131e243a2420384060d0a126c24d049216fa81dc24f04a616fa81cc161130140b60fb86650c59325e0258c9683e707cc1a0502b961a29ec2df46af84b21aba481c61b12061d1a811c75515c140563aa8c9c999b33344ef44138a62104a7efc5610c3930e62e78ba096a32d4461c89dc9f3331ac3404f33825e155261ccc3914252e66144821b044a0cea0c1c22b03052d664db89b9137a229c4e0427784ee0dca552c2a505f62e6458682d691ef3ccc4e645ff8b9a3e82297c10b0771104e2ff8b250a5e17fc47b8de1082523de2ff8b590a5e3f7c7f887391549215e18187088a5f17fc5aa8fdf0a6e0bdc80a8b250e2601ac1d5852911ee006c661857b087a3e6429788572043012c0248688a02b17fc17b87130a6e15bc37d87b9054e01ac00d83ab087a0b6c12782570c6940367d4871e994332844f74915922a24f44b58a5e9feb243449c896314bd3fc61868c6c81f31d5407c8c9c9fbf17fc7ecc2f71625396617e8fc105ad17fe72c8f9f0bfd3f5e37586e1049a0a227d9c641134938e61558e389f3f0bec4a94f858d0216727a9c49d05713a2625b89e29cb317fc7c28e590bff00d42ff4e69935e36c44be45ff8bfe0bf467180aa9cb30bec72c8c6d0e1230942e088231ea630347434e599f663964734860111f539a63878a611862094412c80771cf218d272cc70f1dba15bc3338e351d123e7c2cb82a709aa168c53482290065104e7ed8c251cd2104c4118e589ea730947a94e93854a0ebc7494fa19f422aea7e7c22903093f0e15282fd1eae0b5a7e0cb0d05b13ece73c8c1481bf037c3914eff9dfe03e27afc1791ebd39a650b8a13140e286c4ee8e691429) (q (ReplayFast.packedGroup 6 0x21c2577caef134e2744516829d0a520aa44f984131402418c2758e9d137a0ec472c4aef93a20bf467a839507322bbc4de4cf5945a274415489f30a52104c50084eb1bb62dca663c4e516e52f060528f48973b00d480442a997820aa451b89a685532f0465a8bb71e420bf438482a9173a1dac5e690ab00690aa65e08bb71e420bf43848ac316260aa44de85fb00392fee0538fac978314a45974ba78e2a300a457c4e5178111ee295845b08ce3fca154ca2d0a522e9c15382a9115e0a9415386f70df232ac3008b2f1a16298466383ef095a3a3c23d84df20192e9e5db85290c020c3c1e281cf05b129565fd82be87c3133c26680e107c22952591c2fd054a00d459146a580ba017c3524b2385ae02dc05a8b9f014a04ca590cb21056d2c0677b835d18f514a617e8b230a522c02591c11721ae3962580cc471e391a5608b902a8cff2f5420985370cfe41e4035459788261c242cb84ad09be01843838ed90bee1dac34a85c1162629841d58f29030e2c047cb8f5a960317dc7d4469588261c242cb84ad1db6018438386950bee1dac1bd817b17191ee633f86008d2b104c76c86950eba180234ace0b0cff41043dc80610cfe2c042e0800f00c238546f48f790d2a12b426f871f119e231c5f88ab71ef2208c1598d371716317c50f4b018a620184413469580c237a47bc8c250d29209e3818709061a1daa34aca1b00c2126c2628a2d1446170c7c68a2919ea2c8c46d88d911ba2ecc4468bf10d2a2e9c35f8483104d1ee61888c8f08250186030850b0f7101863a880610826305438787b90ea637f43838b09061e2c023dcc06105fa104c3878de1208243343848035015616d43dc459590ee2adc59942c5820208a4162838880c3165473a8f0700c1165628784ad0e1e0bf460185950e111c1618887049c7f3ba4620867d1c7d38d625b82b29a2714ec60fc00d1f6e3eba51fc7511a8a28321ffc5e707fe28fa54ec2e114960d7485288cc947f192c51f435f91ee2752014c65306be00a21a1ca9d068510265038a0b0c722832045c6670e1a2f548268dcb0812197459b814b01163ef40308d128cbb15bc333859d1b961c3471a8f7102261972204c56f0cce16746e5870d081610241f58e350226307a774c7111dd13b9e2178ee68ea31d445db51298a3a2b22893c06b075a33ca892c9fd091e27ba891c9d9091e275a890c985091e260a684c4691a11447e03486b2a23b271c1cc89b295db2bb439d511b929a24b403140798bb618e45d088a315fa01f449389a9132a01e41ca82a505fa0b5a653cca711451a1e233822b19061a04343511995aa210439184cf068a02ec19c431d863a3394006897d074a0b7c57743cf8dca0f3c3705117931a19044c451158816168a7a1c14312f92b3e13f8f4287bb04c43ac830106fe2b3c1ee8cbf050a2c0c61f9110a13f009c701909f057d404e4f189e120262cca5c0c519170121d6386887485470a8415151139072224a888c37f204b1d6c3a14b378e1a2cda53bc5e714ed29c6204804e8e6b15b40bc8a7115c61cd4812510d8e1a38d25f1c56d17c5028e05182ef0591423e33e908e9b63179c6d850a38eaa2b7a693d0a7058d0a8e37b829f05463b1c1f5801a851715bc32f8d2684970f5c1ee824b0515307e2b7870d0c66326446b8eeb04ca00ca53bcdb111aa1d2a231ca7708c6307a6e6c8391011369617c82da9b0f37341df4d138ade16742cf822d1931302608885549513380c15d8027057e0a541ad8be68d2b170c34a85aa87f31dcc1fc8a5c91631c541d78da4909309b42ed81ba8a4b2ecc45842b393c6279c4ee88a713bd099660a85250226361c1328c15109227e42478525195a1d4426f83110e12276c6368c8f0b82281c5238a090ab2428c46d887b108e1bcc54482b3095121261328c150a4a32b43a88711062231b464788490e923a1c1ca8c51054a4432424ce8911b62ecc25b89dd1162277a132cc150a4a32b43a88c5b09be24cc4ac8901138a27ac4f983110e12275c6048c6d191e17044f689ef0ab21a4c42488630e8a046c08e88dd17e2344c132510f88b63b0a77fceef0eaa3bfa886c5292163330c00d4e51a162288a5aec56d16ba167c2328e50a217069c01a910b06062c1414e83c4a217069c01a810ea2131a8c1cf87469ad3313462ecec30c5d096e2b18d6883f73174517419f80d6067c0fd86ad04b53c167658f04a20f167c2ce817b081a013a882c0a90a3612ba881c4610d0543de87b89fa88bb117476151019c46243287fc3a9067543f6356806aa1f7013c29390f9850240f287bc5d7140143d63478a2a9df30a7477c90f388ca43ca7f0c5f3050e075a77cc2ff19ba3be47f050f388ce12b2876c4570c553356353804b009a198c372845719aa43b431750f18cc6122437050ef9dde0ea41ec50ed9b66182a875c19b0be6182a874c6ab00d5439e2268c168c1715d43054cd58aea1c5466a50e58f1228ba871c9fb0bb62612870c9ed0bae27ca10dc21b0515437e25e89c8a1bb19c459c50db82b6001c01382b701da33fa86ad0d5139143660cd82d921af105c79650d5897a270a55ecedb1579434e3a282450e9143462f885f502852bce1858af2a1431c448508ae30a3e0de439f4e978ade199c386873b0b3a2bb62318aec94c71c3439f851f172d05064e3814113090fce3178a6307e6) (ReplayFast.packedGroup 6 0xd43718285218e013a817ccb3201b1d8c0988f1715e53ade2e08ee115e63adc72d500b89763bfa7dbc27107791b5609487630daa12248774fb39f663c527a4c6550c8e28521c7c4171e5a0e3c7db82dd0336445c6238f491dfe14a479682d705be1c6c8298d65116e2b548428c351d9a3b4c1ae802b21760344156808f0e2e027485c8db91e0d3ede1c7841720153dbe6c582dc9e9314a420b8f2d071e0b740cd911705ae0b7c77f871b20a62a5c6b2438f9f0e1c6c1d781a3072a105c7968eff19660b6416f838f1e2a2a44829874911b62bf437f8d650b823d221c7ceff19661c6c25e90530f020e3c7b78ecc9e9317747a489889f6712f477f4fada0ba41ca7d4c6b30dc53e5e509864114393dbe7258f9f19653d7e0068ac09ebb1d8c8748f5b80d609fc3714f498e363d2465490529e933bfc20b8637097612f47838a070a6a43a40358b6d04fa02743718547095d3c5678a8a069e3b3ba450a865712293ba632486411fe93b6e77487391db53c563208a0a9dd33ba476d8f79222e3b3417290530ebe2d02783c9f10c8227b277fc9e10c822772774c9e7006a3de476d8b2520a61f0478a4edb9ef23ba44c989d505ce0b8482989ab006a3b6a774c2df222e3ba44e582e705c2414c76680350e0e043c7bc4ee9a22e19044e782e705c2414c76680351ef23b6e584810f8eba043a766cfb313413a8e3868ada9cd317bc04946a18d4216aa669c55910f22b544218af905621c8262ac35d1b71161e2c38cd2967718dc457438f871e17c447d4b0b8aea400a560c529071d149676584b489af0bc482080a7006a02d21c7c525082626cc4d8838f09ae13ac27089c1136a31543a98b0889af26bc29284d7167626d226bc525082626cc4d88e6905e22c2c26b83451b722b044e044d79cd20a74178838f171a3d7c26b4b0b918e2adc58589bd13721a4c3a38aeb872a2baa734cb0b137a39a44d68525071e265462a89c11fd62dcc46987871d9a25f401a826d05c23c1c1df4e69935e39a465589b49cd3149459dc4b7136114961c7852519563ba44da4525976e14945978f208a4b26b42928b0b1cd21dac5db4b0b871e16862fb88fa8a4b2f541c744158b422f2472983e18ae2006a1c7c38f0ea226e420a89b3164a1adc1f090c312f90f864e089ad136e172481790cd034e27044da84e5135a26dc4a6892d132a3a6c7f58fab12da0b8459088cd118e1954378829505261fd4718882107c20afa20ac38f1f3e14944db838f0ea227044dc897d0b9210544dd8b0b0c823a8c25683f516753a8e26f8ea2882b14941c78713083210f47ea8edb082a29821c7c9b9071e27044de8693136e170c2928d45136a3c743a2875519f623744dd8bf11dfd3c7607988db176642b277fc639171626ba292c9b91dfe14944e0838f176e3e7c3ae80aa8a4b14946a280aa9dff0c3c56189c11ede0e3a774c84f137a0c3c4dc8ee9135e00d434984831bc21c244e08eff136613944318f0782322f3277fc597212a1c4c096856f09aa326664c8eb09dd326e41878c9518da0e3c6f089c09dbb17ec2cf452597aa26e43a880f311b626f429289b69d9b26e476689c11db31d4c6564ecd9c162f541c74c5597aa1d446a28c549cd339a46a289b49cd326e44de897d0b9e1a4c1da80f311ba2fc473441df82b6077c4724e8982620bd41ed4e759c4a0b32735ce63032e293270acb1f0ce22b24690874302ee30fa6edcd791f26297a528c64f06b2058c4878a509ba31a641cd874695af0b8c51c8ad71495371614a80950575077e37686f103bd36f66e8858b0b12056c1fc45b58b6a39e25a4c6f5014a2b8c2ce840d08162d240274d499d9612b25aacf051693417c04e42779456279413b8a2b13ca179c4c885cd1442170437a8b110a931abc56c42778b82173451085e713221bd4716806b022e2d22064c0c9011d07be17c909a811314d40358277095a12bc2068ec901123bbc02781ef067109de28b8ecb0a8e152413b4b498b9a179c5108ad913210f8601083e0815714a405548b19e5a0b723dcc6fd005516b62ac85ac89331d4424c467f8f72024a153c2a716910ab606882ac85430a8433f40a3853a028a06cceff2029028615288b080c32d54030401b8142006a066c0cd00350326064801a81a3034400d409d813a006a04dc09b0035035606a801a8113022400d407f80fe006a00bc01701b134de85989c69a6728ec37f85d3131d235646a8b8a9a2728044fe89f913b21a4c7354cf59f7a2fe2096cbd50259338e4ce8143136503ce3a28dbd01e504b632f80350cce19a4671812d1799338e5db876b02562f3262acd131369307e0978d48982b271c24789c497db31545c4467f82e60552318cbed21610c1e1838c6c8c4f18c44f743419dba15bc33f866b0682189c801409f8036027c257467f8a620d0433f90070cfe197c2988341183d19fe7ae85310cbe305433f8a0e982b197c60a867f13e930566e2865f0cfd2bbe25d8998957b12ec4ef46278e2610f42058abc8683189c1a08c148c4f14c41a0825f051a0d0633480cf0e2619ac76d84dd087a189c7de83411d9a213251fcd33131d089e1d2871106de327439e846707ae0f5407f8227009d21c637c82d902a2378a154c87105522bbc51f40ab85fa00d4671810f01552bbe74489f28fdf00d43f7487195de0aa44f989e31956))) (q (ReplayFast.packedGroup 6 0x2b541a9871b094224444f7893b13fa189c89284f58e4a190432a86570126200c3f98353052233dc472855d0b0a34147f68aa71d7512860a083530522229c2ac8843182a0e2c4f48a010942325489044a18fe621e40b085c909420af21c5cad5091e27cc529875f10060d4c38d8291055e0c4c45284c7064a32541ca87ee8283200c56a829114920e645b98637204e2cd40ee838b09ea160407d87bf10be05044f784130ab222544f441418732200c56a8a4909ea160407d81410e262cd405d8b7309be13742c08b1a82832b545b98a490c6e200c1cc902703ba0e2c27a858101f6217c59a83b511ce16043f98291055e0c4c0a08b552035239e7cf838a90bf0ed42f885750d4e182c6b4804d19aa092487582888f7f0ed456a8353093636ac6dc87bf08261c4c2ba8f148f7f1fcc0a08e0b13f113d61c586b515aa2dcc4018399166a039452484550c6e0a446f580930fe60d4c38d84f515462a2c15c879702ae225c32c860901f634843df849b093e104c66586268f7f2b54524838b0d6a0a4440183991bd62dcc22a8093166a03943f984f515461e5c44b86591516409c30987c90272059c0d3804310be140656a8b7310060e6459a80e514921154148801d108614ec263850089eb0e2c16f82e109ea303c4c444f587160b7c4a9438b95aa2dcc4018399166a03945248455204e0a446f580930fe60d4c1c5802101021e5c3c9878f0fca1eac3d8809915d2127c063805d0c2e210a1c5c2b9057a0b84011813905521e5c525907281271fcc56a8353052213d44ac809312e60e2c4a88a4916e61efc31b84df12de292c68f896312d612bc2b7809105720af417081571dba25123dfc38b12a213d44ac809312e61fcc56a83530e360a445248b730c6e137c3df89450bfa12bc04882b905be3adc86147bf873201540298051007601c401b803906a62bc417089631516055c1458d21122a25a46c1438b812625cc56a838b12de0d4c655895f15622f3c3918c6f12ba18dc32584df12d61c4c4b1856f03f240021c5ccab192a0072049c7f306a60a443df809105720b8c4a8803b006e014c02a803900a20e2c7fa82bd02b6055c16f8b4b128a1bf427a8959124a239c4018ad5179e1c8c5bf863701f6192c2c284df12de210c143809312ba131c68c81938fc23fb2049c1f9012602740c981d698e331c440d4b558ab2225626388428f7f2b5427a8dcf12b10e2e37e84f512b21fcc56a835305220c4c70b895d179e1c8c31b84df0f7e007473484af01220af40ab8eb10b4a1bd42b7838a8f7f2b541a98e170e46137c5e7863709ea25644ae86fd0f7e0b944a28e69084622545aa8d4e8f7f2b541a9872309be1efa70bce1709be13944af87bf05c6254417290b19c6625123dfc4f512b21fcc3df44f595aa13d452950ad8a52104a27ac4eb12ba13d4298895e8277161409d4b85970a2dca855c4f10a5942a63ad8cfaa14b0d14296509b869a14b284bce0900d512ae255884c812717cc049507d86a23fb2559cab30d9125e65a28978a0f302a457150738f92059a831c19b03ad3b963258ee4a0bf02742584beb803215f45f5504d8452040402748859a1629820c5c18b0d460e6c442504b8ade372c33388d70b3a38c6116863294ab0584170835d16e625b459088cd0cae0a5414987f514aa38c2817c7151f7d19762f6865c9f67029c4264fb1825243ba3f7c30f02620f6c1eb8f47044a013c08087ee9f5b1d840064f979eae0cea56fc76115bd2fb631d8bec9edf18ec6314f558e021daa7a4ca010d1e27fa79cc52910453c864e384e513a92fb65f68bdc8b27039c6c143e187c2164c25847d185e217243e84b0b895a2c2c59746298e260a946618713174e38ec06a80a109ba01ac08b86289e3b1c343a990a89a2f17b468b4f158d4e18b2769c3fb0b19395e3478e569c6714d48254cad929636443a24bef8a6a3dba426cbef02f6213425882c9081638925f7c2cb17de0b3a610c099000e3d525f7c6f9212e38925a2cc41070a2d121f0c57307c12d162918c4115c605ec5a282cd0df244547124b45988205ec2918ae30956168c61083e086c713941b14aa58aea2fba380cd451e2a1c0429a8aa48e031c0447d8cab1e2a17d45608b45143638cc5114b4595821c0447d8cab1e2a17d41888cad055214d45a28077039e2cbc2da806b1cb20b6c79086f7072a29ec1288e8f0c6a3b4c46c8fb09e2b23ec38085290c011c0647d8bd5006a2edc3808b449e0f13c43c94eff96de1232769cad510f239ec83e89c495d313ac57441b383661092766c575174d1f4614e81d9110623645bc87d11bed162643c8ad50b123ce438f4eb78eba1c2a659c3bf04ba1b9a07dc0fb1dfd0e3e1b084fb0a5903ee1c7871b01f6414c7d684bb1e0e3adc65986fe9d6f3adc76988b51d9a2adc4a54ecd9f2e3adc769871b01f6414c45a8ab71cfe0e3c7d68c25117a221c35088b715aa3d2478e83610e4613c427d90b90a623c52297c39d0a5d2d961778b6499671c6c07d90531d6e3b4c1c782e31d9a2cbc51b40fb9d6e32cc05acf9f05fa00d405b80b5022203ec099875d0e0d3ade38d8eb720a62c946594eb79d6e3eca805c2f31d2531de2788c769f2f0e3c7cb4edb89be14b275bc63719660e3c3b181311d6e402c78386fd0e3640bc76d8ab90d1641342aa84291d9541363b184890c06) (q (ReplayFast.packedGroup 6 0xb7c3b18131072a0e42001c8030fe62b541a98291055e1c8c26f8565000613ec5d580e518e6082c19282df063a0e5414386170fce27aa001cad5179e0d4c391845501060854011809310060a443be87930f2e1edc3e387e5047a00740d380111086000c2508087000e04e419183290742031a043c08315aa2f3c10a83530e46115404980230f2e1f943c987c70efa1edc401829102ce2dfc7f68087018e017408686268007000c02b8005126e059c5588b7f211908f6041802315aa2f3c1a9872308aa0854049877d0f6e1e3c2b2880305220abc29d87630262082c008823d10860c745798395204e2cd409c8087098e37e406380571ac1159609d8009127e12845008313055e2214807456385e6418a251cc73047b0a44049808300462b541a98723179e11540088843042a14ec3f982b9093e37e425087cb1265082e0418ad5179e08541a9872308aa008c09d809310061fcc1488b4b0f720b9459a82b918e6388411e849f041512860418ad5179e08541a9872308aa008c049838b1e0d082e2638df881071fcc1488353057a008409d809310062b545e7872308aa03bc25085810106082c3be8e210f6e1eb4421861306460ca408680810d6e031a11ecad5179e003c4018291108600ac309902684171fcc1488353057a2b5439184a30fe60a441a982bd10062b545e7820b0652020405d8deb021a0e5404184a10e4603bc31b823d0122307438d82af0ac60b945bb8843063a02642ab87a70f62031c2628565138a412445246178ec63a222b2c5f90b3e16740b7840b1e5a023a2b1c7f305220d4c15e880315aa2f3c1058329010237ac39180ef183a003c1cc80990f521ff401582e881071fcc1488353057a2b5439180ef179e024c401849f0106158c1058deb065204342638d1c8ac7020c24f80ef08aa008467f44a18fe60a441a982bd15aa1c8c07780210942127c041809915aa0d4c3918bcf08aa024c40182910f4e1eb43d8877d041637ac19483a1098e031a250c29110862b545e780fb0c121fcc1a982bd0e4603bc22a823d0042307409d800f0126200c15784a1143224e471082e5041637ac18e90eb0652284c04085650ac61de43bd87b70f5a1f9430b86b79b720262250cad506a61c8c0778bcf08aa00840498803052223e4472877d0f2e1edc3d687e518423fb427586b6847b04ec1a987f3001e28ac5bb89d105220af456a871b0e46137c04884af1abe3e0a09dc09310061fcc56a835305222f3c3918c6f11a21154250849b0d7a13c409d82bd00421df43cb87ad0fca308209dc6bd10062b541a986b518de23443918bcf08aa024c27880230f2e1f9411e84c70f920a44421800902751c9629d8df88943128435ecad50d6a2f3c32588d106a631bc39188030d7a002439280e51e9608f409c8da30fc11c960118ad5179e192c1a9872308aa2344637809310060a443be879700221edc3e487e51086059c11e808702723fba35bcad517560d4c3918bcf10060a4424f80951086031c08686b68d7b2b541a98723179e11544688c6f0126200c3f98291057a0084077877d0f2e1edc3d687e51842127c04a88430d6e185e1cf83a10c2e421a35bd027166a1c9430b44a195aa0d4c35a8723179e11544688c6f0126200c3f982911b7213c448089330efa1e5c3c987ad0fca00243df838b95aa0d4c39184f1179e1154049880305220e2c25046278412409a11ec35305220c947a5823d0411128600888428283024c56a8353179e1c8c278908b08aa024c4018353052205041c58842828315a432488031ad6184c0a0438b898e346409c8f4a828334141944011842a3c2409d400f8fe62b541a982910716384c00780110ec22d02008c01102822b544e88bcf0c96272c5ea814280231adc007c1410fe60d4c250800f13921d7c3138a070d7a30746f28011130d1af60b08c95130d189e2508141001e213c4e4400f89420504049880315aa0d4c38d829118f22f3c391863708aa137c00785810bee189c0ab8023042a167c613828b0f2e1bd43e4801d034e32540b38f2102721af479e46278942003c2fb83530fe62cfc60e400f95aa0d4c39184df179e115431b8c791562128435a838b0282024c3f9829101f6182431389cb13f624343af8e21042a0af404884b3001e2aa2313cad5179e03ec30483530e46115463c8ab109420e2c0a0809311f2189c48289c70f2e1df43f287ad0fde058464a89848fdf126c40187f306a60a443dfcc210579189e56a8bcf01f60d4c39184df07161fcc14886270e262b545e7863706a61c8c26f81f911f2182422a8c791562024c40182910046056c3cb877d0fca1edc7f68e3b00fe031c02e83a103d6409a250cad509423f8c154472580ba031a250cad506a61c8c26f8bcf0c6e0e2c3f982910942281c5068c6f003a282c2fd856f0b3e055c313cd8f05791286250871b003a17ec41344f58ade400a250cad506a61c8c55884df179e18dc1c589fb1f0207e4585438ba15a050456a871b071634dc529438b95aa189c17b8ad509421c943b083531d021efc7f18d0715aa0d4c4f9838b123224fc27584f48f7f2b546dc89ec8e4b1d8456a830f15a63a042f889fb1fc62802250c14115aa12844e38cab0c4f1c6c4528a52894312840a08ad506a60abc1898627138a27b4427871b0e463ebc56f88a48c4f2b541a98db88943) (ReplayFast.packedGroup 6 0x25bc01c803b00a2014c02a8037029a3fd40b085db0c9601cc03788a311421f5c52c8093196206f44a8894d05be061c0c2cf1705a905360c2808b12ee25241c5857500e601c40a68345094225cc22e859f0402087c31b86690b7e36cc1b689510e420b846c344a1868625bc4a4838b0aea12822d2cab3194505361a1896f12920e2c2ba814d08ba25cc250c2e50bca328c2d288bd030e2fc425085be88bb0d0c4b78185011625dc4a4838b0aea01cc03a845d0b3e1a2c31b834112ba1b144508ad51492318c4a88ad312bd1696039806f05ca361222ec343030a25241c58575034e167c1a0845d0c5e18d20a6c34312de25240458977071615d40398071040216fc0a6895106ba0b841df85b70b0b179c4aa4201830a0e2c2ba8c8c829b15d41c5903b030a0534100871503ee40442c286251cce169406880cb14e116162ba85850cd2032c03545858e2a169431583e908b203547614201829a0804335859e868706141a18cb712c50d0e4a4808b12ee0e2c30581870686188c4a8835d0b09188e04589770716182c0c383430faa024c4a68ae7117a10947ec89728b0b2b9c40e82e11efd1096172847086870584039806f037a08ae2f08954830b25242ba81a700aa014c028803b006e00e40ab88d706863fd40c081851f9e052c0a3804d045610944b786a71ad110960458977071615d403980750c96176c21289730b7e1a2c35686c300d6228c4508a59001e25444a6871521fd0d0e0d388d702ae022c4bb8949071615d4039806f00e216144a8835d05c208b44b78425077e25cc40d88190fae1fd400781b9056e25340c3828f0e2a16fc7cb8c43068508b632f822d0b5116160d388d712920e2c2c286230b5225ba311c949034e235c2c28157011625dc1c5857500e601d421289731ab6345c6ac814b0c6e16fc34586ad0c4601ac36288a115aa003c390894d068a43fa2c2c59b045a15d40d3865914ae40bc2c246598aea38c4317c7150b0b050c4a6442585ca0a8a116c5750d4e3134116862e854717942c28ca281170e2c21289631b963a5c0ab808b12a21d543ac897312de1794151862792920b94309c6ff0b0b2ab46e342a39a46257c1bf8033168a12e44ac408b884a258c2ba838b0cce167438683b50116423c15190928117069c1c5842512c6022c74b85750cce372c386904b11ae18b435386ad0eda14cc03544258e1a0e2c2ba861312e6189c4a8842505c21612212c38b0c2625cc3138951084a25bc2ed807300e21964089894d0b6e0e641de45b7871615d4039806f103620743eb8bf10b6d19661c5861312e6189c4a8842512de176c2c0870d0aea069c0398075129241a43ea8ae70fae1fcc40e88a315e23dfc3648ceb129a0d1431b868b218a1d043158a67221d189e1878df08c271c342ba861305ca1612309c42512de176c1c5857500e601bc37f88bd17e22b9c2dbcceb159a0702212c38b034e1d444b985df084a1d644a8855385ce0e2c039806f0dfe22f457381c1030e182a212c5750d4e1c34330862d0c561b8c3708665048e115c1448ac919210e2e2808553084a0b7c1c58575034e0b9c172895112920dfc65f829d058e2b2c2db8e0e8b0b30144a44553807200ec028805300aa00dc1c58ff50b8215d40d3807312ee154c4af856512e617c44b78955006a192c5c488a115aa433c4ae87130df605ac4a4800f054a25322b2c58312bd154e4bb84250aa625cc17382e512a2252414e8c351b16398a2a9c039007601440298055006e0e2c7fa842505be170403980750be225bc32586c911422b5438385530ec2252417089508aa715d461989511cf62e9c4a6416b92be12dc0b58958884b1094280c52912e5128e10f8c3e89431a2c6754425871617040d3807300de109445e8ae720d2070424fc1871cc5109601c803b00a2014c02a8037071611c47fa4391814e256425d8954871716ec4aa85eb0bda17042ba897307160b947318948871725bc4b9807300de01d46b288bd17e22b9c41786c91b8e109431b878a841732e413741a19f1a39220a0c00305ca0682072c1290aa63b8c7bd4087810e13c42778796810f1c8c38f83610caa1e5a041c56f174d004634086751ff9000e56a8003034e020c5d580108007050456a835300061c8c3f982af1c96339400e820b0945020e0a08ad506a6000c39184df10061fcc14881a700220394639832505be0b8c1ca87e71389004656a8003179e0d4c391845501060854011809310060a443be80110f6e210c1c583a1073224bc2508087000e42221c5cad506a61c8c0418803204e2cd409c84c7010d050656a800f00062f3c1a9872308aa020c10a80230276024c40182911282274c1cc9027166a04e407287970efa1e3c44b885d0282210c2638d61010e069c280423d9b1616fa0a0c2150b0a184c32c4003801e04ec00189410106008c049880315aa0d4c5e78723042a115411e8391204e04e41c581a702c23884309808300462b545e783530e46115410a80930f1e0a441578141108600346b0872487172b545e783530e46115404182150046024c3c9800f12820a44008838b010e210a1c8c08300462b545e783530e46115410a8093000608f43be87ff0f5a003c1da87f3052200ac00882e90572210c24f86ca847b003c09d8a2b10061fcc1a9871b05220abc18980dd09f603946398a0f064a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c6c1838b0c6e3ba42fb89550baa371c024c157177a167a007c05500a6014401d80370072022c48a800f051e024c0dc8949040225440a6897300921d444bb835d07163dfc151881b02ae31ea024c08b029a25cc10089510372252400786f70df200e402a803b00a600dc0288915034e01c403a896f1e72249c0d58963029617b46ad817d0b360134024822b12ee2bb482d875309be218c4af422b811608044a881b9129200e402a803b00a600dc02889150c760e2a0d5c14d12e6022c4b7820112a206e44a48093001e1bdc37c834311521e1c7bf83470a01053610081b90072015401d8053006e01440458915034e01cc03a81ab12de17941d988bd17e205320d5c1b9129208044a88093045617ac1e781ab1a4225dc31b835d05950f3e0dc894904022544049800f051e055c1e7897706ba2c1c7bf43cf8372069c007814b045617ac37c8d5b0b361bdc5768757001a1402115c1b91292003c01c80550076014c01b8051011624540d3845c840306e44a4800f0072015401d8053006e01440458915034e08ac4b983cf12de080422ecff50b6e25dc250814b03010806115897304020f3c4b781b9129208ac4b9800f0dee1be422e867112ee0504280cc03129911761e7896f045625cc0498d2102ae184a1e7c1b9129208ac4b98093001e1bdc01c80550076014c01b8051011624542f2845d0b0a25dc45d856484570c3c4aa81bd12de179c0dc8949012600e402a803b00a600dc028808b122a140c22e41bd8ebe341a0dcc29d001d024e007850105ca0a744a4400f807200ec028805300aa00dc0078ff5037225cc2ef809302ae189c0de8977001e06e44b9809302ae00e401d805100a6015401b8ff50bbe184c173895107222d320dec039007601440298055006e003c7fa81b912e6177c049815701162454039806f0b6e39bc4a4887f0fb6127c0de41b9811600e401d805100a6015401b800f1fea024c0ab81b9045600e402a803b00a600dc028891500e601d46e387d50fae21e44518e6f12ee1d444b78f390c721b0a0dcc03900aa00ec029803700a2022c48a800f1fea156c049815700e601d459f85c10be225bc79c8639194e1b0a007c09302ae022c4aa83cf12e617b4007896f1e72179c2a98b3f1b8d003e1e789730bda2a3c1e789730b7e024c0ab8781129215b400781b88b7f1e044a482df05c23a043af8950837315b4039806f0372061c5fb868b0f0225243a88977182625441ae8f7f0b4b2b7440b400f92be1d444bb87d515aa003c4a68c45182625746638950879f25542f4809302ae00e402a803b00a600dc028808b122a01cc03783cf12de1a3c67588a3113e1f5c55b8dc7037a2ccc16f88fe879f25542f4809302ae184c2f580930ada0b7c17282e7129225440bd8173186a3bf48748b6f0ce60f3c2ce82c907d2026a2a9ce7319d5053634786c6812700e402a803b00a600dc028808b122a05344a4809312e6154c4bb85b70b4a258a2dbc2e502c2177c6b38b0f1b8d169601c80550076014c01b8051011624540498973029a2524172855312ee16144b78d210072015401d8053006e01440458915012625cc0a6894905ca154c4bb858512de255425d84bd12b200444af458580e601d42f2863b0b49154e0498973029a252417281ab0b8212844b7803900aa00ec029803700a2022c48a845d0dfe22d455b90930e222534347880c835706ac4b784a185ca00e402a803b00a600dc0288e411fea05842ef861283570b9401c80550076014c01b8051011624542f281ab08bb01540298051007600dc01c8ff519622c3c5f441ab8ada06aa049c09312ee1d444b7808b029a252401c80550076014c01b8051122a0d0c451887b17d2258c2b685ed0b3e17b42b686fb0e4e1c0a049c08b029a252401c80550076014c01b8051122a0a8c1c5895108ba257c609808b0072015401d8053006e014448a807300ea25bc79c86c51146228443d8ad501262fa47b7894d12c625742b68c4488bb00e402a803b00a600dc028808b122a0a8c1c5895100e601d4548896f1e721b14451887b17d234944b1438b86ba0b84165cddf1efd0a8e02a805300a200ec01b86371dd215b442d414d811605344b982a305960b3416f8303068a25447bf881d17e21e044b783438072015401d8053006e014448a86b51e7201cc03a86c519d618dc31c85c11ba6258a151c08b029a25cc01c80550076014c01b8051122a01cc03a8309014e28c44aa895912de3ce42f386c7114621ec3b889630bda2d720a6c14d05be0e44165414d87220804045814d12ee0b3410fc34506fe25446388f7e829b00e402a803b00a600dc02889150dfe22dc56a82cd068a2dfc3908c6f12c618dc690896e8117069c1c5814d0116215c4b9856512e6255401a84bb12b205ae180813115fd022e1c5857512a205ac4b982e70116258c0d5896f0cbe34840ab8613040317a44aa41ab80e601d42f282a31946055c45e859f17e22ca2045c16b12e62544045897700e601d403e85df117a2fc410081ab12dd08064a8816b12e6177c2a9416b8402022c0a681a712aa00d40b5420187162a444b78b3f0b0a0534548896f12a2022c4bb85750b6e3dfc7b58345069a0e544a686dd053a1c54318414d811625dc039805500a6014401d803700ea00e41a1896f029a3fd432585db0d92022c4bb89490686) (ReplayFast.packedGroup 6 0x2a645a2805683ff0b2c4a081ff1252174c02c893900e224ac14e8005128624bc1cc8fa1166e24f202dc1ff12520b2c038892b000a250c02c893900b624bc3ab838b127d07fe038892b00b224e4002894302f23fe43958bc905da0a9c04d81698ae2301202dc92f12820b7c17389291cd60a9c5e4809b0eda15c486e4059800a250c497807112560b2c4a08031186e0b9c4948e6b1a8e24dc02bc4b912650016497807112560b2c4a08031000a24cc02b8c3705ce24a473584b9126d015e38d892f00e224ac16589410aa6003c038892b12720a7400289330596250438d892f006200bc4718767079e015c37f88b7117a211456a8ae7110e3a0c2d785b30aae1bb449e865f165a2ce449a892909d636e45dc81bf178e0d147108157059a114c5d44057859607fa002c2cb0e3624bc038892b0aca0b2c4a08031186e24e41c888bd110e2b9c250880500e224ac02d8059005e001402b845d1252174c0e081bf0b5e099c2ab86ef0ac205a4602893d0f861f2438a87dd223608241cc834d0645159649789410aa70b9c4948e6b0ed11286165894100622ecc57e84a11272171458b44a180e224ac165894107220b9c494845d82f22fea038c2cb128201c449784a105be2c4c49685531286000c441845d0a0300c42804553859625043ad8343868624da280c5cb1b851286038892f079e117649f8763126e0b2c1ddc941068712f449840718596250401882e3068624dc1e7893f0eae0eec49e85b3110e22f403843cf8596250401885cb0d26386c51d43bb80620b2c4a082e3186e24e42b78943072222dc0018ba712590e46165894100e301c437f4343876a0b2c29d876d0ed200c44a082e3186e24e41a18933072217e41dd893d166e16a42058f2c877700c42d9888711ba317a1c8c2cb12820abc494800d0ba624b437f81db117a155c44385ae86870b2c25c8940859700c4017834312720e44165893f114e170c58a894311121d543a987db125e24dc6a68929215e259a165c391068624e43a8875f0eba24bc018802f05962c5c44487db1a9a430c4944391868624e4018892b07220b2c58b4391910e2374575874886870d0c5ea892900620e443af893f0d26173c5eb4391925624a449782e10716168449f438b806200bc34985cf0b621f4c5d14343965600c42e085f7127e1a4c5eb42cb8b8e24c20ffc94100e31744498405585c624aa029c0530b4e1802029c9390b8200c401785fd12523534497875f0c2101462b9857120bd00e60ff81f701a2032c21c804e806f28043a88a02803f003c00f802f14bd003e0388973001e251417d834300e225cc0078945006e00e401dd0af218100e601b895f12b212dc4aa4037871601c44b9805100a600e402a803700760b2c6c1800f128a1d4c3ae897712de31b44538ff4871701c4383897286870d0c4bb800f128a01c44b9830d071632544b7438b80e225cc02880530072015401b803b0596360c0078945114e31b44b14343801e25140388973061a2b0a165c00f128a01c48208972858f0dbc64842a38d9a1552145c67115922e02115c4891c51087e28b84f682eb2d14259840d08162d0c73a414d8bae18e411d40739e02029478240718aca01c44a88073001e251429a806b18620e543f18f6a80e301c42b2407380e61592049c179037101d60538bd102ea3c02039c00f128a01c44a882e31cd62522038d0b1001f01d44b9800f05ce254417289490722160c6af895e80df0a941d282dc801f0144029803900aa00dc01d800f1b0601cc037807512e6174c10f814d12ee1bfc45e8ae70382061c460878700e2024c1de895105ea398c589894902822532049c05100a600e402a80370076003c6c1807300de01d44b985d3043e05344bb86ff117a2b9c0e0818711821e1c1ca8e631e52024c4a4421f80a2014c01c8055006e00ec0078d8300ea25cc2e981a712de1a4c67588a315fa34ca0a6c05100a600e402a80370076003c6c1807512e6174c3c2807512e605344a4805100a600e402a80370076003c6c185d3043e0144029803900aa00dc01d800f1b0601d44b985d3053a371c100c15705de0b1a0dcc29d06fe3d920a6c05100a600e402a80370076003c6c1807512e6174c0d382af029a22f45738dc720d2055c338800f177a2cbc2d1414d80ea25cc02880530072015401b803b001e1dd46c1407580ea25dc3a8896f001e0144029803900aa00dc01d8d830b9e1a4c675813395ba227a045cbcd02223b5a03ac1a7006a022c007807508261c046a98bcc80eb0144029803900aa00dc01d800f1b06022c4b785cf05fa069c01a895500e601c403a8b2f0e022f3403b84ad196a257c088887109be04cc4338e59224e2fb431b86f71fd225aa049c95106ba3dfa045c08b164a2542045c00f034e01cc038808b1292024c16f80350db62564209895d029a36e44698787077606ae1ca9084829b0b7c00781a7068a2e346688147828e398a049c08b1292024c5758f6a8127022c02880530072015401b803b001e360c40d80930fae2524039806f0382061c549408b80a2014c01c8055006e00ec0078d83034e0abc170835d1efe206c3eb808b1fea1724834408b811625ac1ae82e11efe206c3eb805100a600e402a80370076003c6c1828b02ae371c049c5d512a9022e1ae82e11efe206c3eb805100a600e402a80370076)) (q (ReplayFast.packedGroup 6 0x21044f2813394061ad45078277090618c451781330c5e38f431e842b0c3e2282099c133042118c631d8cdf17e918be48e8711137e0f74313842f0c5e139c70c86f1092e2e6c431834311b203a41c18dfa8c5f016c1be821b0e9a0a6446c88030655189e26984d10722139c044462586b63dda311cc6913dd184e2fd82b28c23086c02d4087837e016a007c00f010d17560078e208b87003c67745bf801e3d32002c005001e32b22dbc00f000a29522d9c00f000a3b9a2d8c00f000a36f21d1c005001e0e8a2d7c00f000a376a03dc00f00f50fe6007800507f1167e00790da8b0b003c002909e8b07003c0028a888acb003c0028bae8ac700140078be68aa7003c0028b94842f003c10b4517800a34a2280c005001e41ea250c00f14b512460078d7288fb003c0028e7c86cf003c1b34465800a003c818445d800a003c6f943dd800a003c68243d3800a32f21e7c005001e36421ddc00f000a36521c8c0051a310e2e0028490870700140078d7e86fb003c0028d0e86f7003c6fc411f800a047a1a6c00508f90d0e002877285ff003c0028d2a854f00140078d3a853700143bb421b800a1dba0ffc005001e290a0e0c005001e1e7a0dfc00f000a1e6a0ccc005001e1dfa0c1c005001e1e52031c005001e018a0b5c00f0ef9052e00787968087003c0214089801e1e4a038c00f14b9016e007878e80b30014007883080ab001414d40539f1635dc4c44031848e086a017c37f10ea00cc65f400580a6250417f892f00e224c402c800512563be4494802f1aca016417f892f00e20014495805b127e015416f829d17f633743438e60805f014c4a0893100b20bfc4978071000a24ac77c89290bd2016c49f8055128622dc43c802f05be0a745fd8cdd02ae1a0464189391cde24f2017c8bd15ce014c4a0893100b20bfc4978071000a24ac77c89290bd200c401781bf02ae01c40028bfb1255001602d893f05fe24bc0448929050e001449d85f3055e01640ff85631e22052c0c140899262014c4a082e51aca014c4a082e5126217a402d893f00b201544a182ff125e01c4002893b006200bc45b88bd00062b9c49681c119fa09740368681074a0bd4777812b07a5016e498805b011224aa02dc93100b624dc02c82ff125e01c477c803502d501664988059011224ac153893100b2066416f807100b624dc044892b220a0bfc49785170262029c57f8f31006906660388053128201544a1805b126e02244959105000a24ec2f186ff116e2b5415384df11722f7449c893d0ada066437b8cc4854f3984038419980e2441417f892f1e0a0dec7b1408980a6250402d89370bc602243458ab900a62504172834c8113016c49b8005127614d420b8071054e24e4002893b00b624dc35a82ff125e01ac0cc892902860d0c49681571f760e9c04442a780b624dc153834d92520bfc719892e80b3016449f42a782c20d0a02cc93100b624dc29a806b000a24ec498805900b624dc17f892f00e22d9c24485451b0212b202cc93100a6250402c8005127617ac038856d0b3a102c690806d12620bfc4978f5d054e013c1a68ec91e010d360ab816f02e624a4495834380a62504018802f0bd20b940df8aad1ac90a9e17f892f02521d8c78b8c8884573c343a18285188101561a1805505fe24bc038875b0a3208ac3a186710cf6307c571422b80aa01c417f892f07020e0c782405580e20bfc4978005127624e402a89370eb642a428c893d069a24a4153837d0e761bdc115893f0c721a3c1c588d91482312a115c2ff125e01c402a89370a321d6c1be874315920d344948005045624ea153c93900a60a9c4a0437d85fe24bc02a893700e214641be834d1252001449d82f307760e440c1814b1df50eee256807087230d3449482ff125e01c402a893721521d6c17980051276066c7f08465159243e4341438b80e221e43978cc8869b24e402989410bbe0bfc4978055126e1d6c0388519193a24b4854893d0ab60df449582e5052205841a68d710fa90df60388055126e146417f892f0eb604c42aa90a92222029c1ee83011da2440a1a6c93900a625042ef8cfc8687015449b42ff80a6250417f892905ce015449b85351252001449d8343082e362c035856d1e5a398c16e892b20560ebc2f5814312590d0e0388053128200c4017893908e2177c45e8ae719fa06fc495815717f50bfe002893b059b0be486c42cb85e64362153c5dd1261092614385f31c2907fe2f9819b213a3692038c93300a6250425d893080b7014c25e894080ab0eec029c0050a5224ea002c055000a014c2e0870280a70154002803100a6156449c805b0b621a4c6d7405380aa0014018802f0b5e22243ed805b127201c40ff892900a63534554892e83ff015417d8055000a1c1a038c05512560014584405b91121f6c02a8005006200bc38187070bee17ec16f893f12522e8c17b892e80ab25042d380311262174425e84bb126e24cc2988535165e01ac20c8055146e12b465a892b09be146400b89430a5a3bcc1a9893d014224b202ac00500d601548428f231e52092474440559e2e2c344978e6300a900161658941000a1a4c3c18500800b0b2c4a08005127e1d8c1a14059897a24da02bc1791ff20bfc2fc81791ca60df4540857101363cd2002c05b126e0b2c4a08071125600144a1805912721db433881ff125a) (q (ReplayFast.packedGroup 6 0x6161bf8f62823f042c08f41539d46044e67d90a91de2130c0c2815318821484287819102263fda0c8cec31f11054e67d84c30e1a1d041e183cb0fcd044e0c2870d02261d0425684af1592101c22c809d0c66054c37d4113822642a467d8c410e6e0a0429c83ad180106162b7857b0afa0274361905e82271c342878bc11faa21d421d8ac8802b1484620850f0e223bac00a81f281b30b9406c410382961fb207cc0890722210a06cc5df02c2241a03cc35d057e243c048858d07ea2e1201bc00b140612ec4ec400b80162b041848985020627ec37e80d9006e281403c89c7223a044c4ce816105220b8458040d98d6a002c184811319c501e606c8cab13f1002e7ab8185138e03644fc8079140a040c4fd81d9133a0c244c28a9d140203e44b686370eba0a941318c9700161c541c984330322013c0fb83f317d61aa46e4419180f228140c289c700160c244c2810313f603644fc81d9133a2a74500875d01f225b431b8263072610cc07b81910142069417e82d487270a9438a822517320e4c07b80a0830b098c1a28309130a040c4fd81d9133a058403c8a0501b227e43b0836b074e2804871864b155e0b7c0c283a51c3a3a221d3c26306da3bbc06c89f90ec2002c18483a707520f1c1e090f119ae17c413f81a503090f063b086d30e150ea633184890ec23dec771812917b50e9e777866307520e9c1e08ee31ef612247d8806a84c703644fc826301f20c244c2810313f607644ce800b00f228147ec89c712da18dc7ab82a50eba1c5436e833b03ee07f484c8dc9086717c435386e284c707644ce8079140a0c244c2810313f6280454e8fd9138d0766178810301b227e4005871513f601e450287070eba28044538aa513f9044e06c89f9161203fe3ae8700801703644fc800b133a03fc61989c681ff002c4ce829f020627ec4ff80792172281406c89f90612261407f89fd1522280479c90e31892228417881d8801701e408190b913fe2814184898513f603e47da887d119e002c52489c68017040c4fd8079140a0c244c280d913f2002c50080f91f6a21dc4408a9113fa2de40c382f7030903e61848985020616244fd400b820627ec03c8a0506260c244c2890521c61a3c5f4904510ee21f443c888b119e228453e8e5717ba31bc3608db508920d94131846b00b61f741c681e9001610ca03cc31301b227e418486fd006e044c78e8079138e0e9407c40d98a760c2406c8ac10a2e003206cc65d01b22c9450045898bc2276207fc309130a040c3e889fa81b30c2435a851719c6040c4fd80d9140a229c4fe8d3d13d2276476680fe8a2f0c2469e8b9d13d1062e34b81fe81ff040c4fd864b0612438c35a853b130a27fc07f855b0b12228206cc53b03161d5406c8ac1160a14ec184800c831734f44f489c70a2e19740c540798d6a0c244c2810313f627fc79c80788cbb34f44f4853b06122c8a28bc309130a0b845ce899c831744745608309130a271c136810321c627ec482865d13fa1a4c0c5874b11ba23845f8878718721b1c32785168cbb44745608309130a271c136810313f61974828899c8cbb34f426b89e881b31bf43aa80d88623305c4918d9886132764188830913d10c4665485fd140241044fe810313f6229c8578a0486130c2425b89f886133b647058a010622040c4fd8a05114e323c4fe424b87de3fca081c10313d22edc12589c70ec234f44fc4103976e092c4e387610eaa1d7c32e85fb0cde040c560830902862672081c56f0bda33d438a8423081611ec08184b08cdf2edc12589c70ec21d7c3aa8a050cba17b44fe85fb130a27644ff876701fd197612584f3138d119e5ea808b806a022c055424b84961684500424b876a2edc12586b51ea9099646b8e9e8497092c0898ac1176e1d4c37e803717aa26144ec846706120992233ca7713f109963a886fd006e3ce4349865d13f9092e5db875313f21bf401b899d17aa261412589d91b6222a43c38c7d15821c447e2424b8ea21bf401b8f390d261c344fe85ed209503fe4ff89f914023ce42f3863b171503665018751006e27e464d90150c6e119c06c839501fe27fc59988dd17e227646898a6b15c2261207fd01519360dbc3a88ef1172e19bc13280ff061e092a164c103070e0b223bdc1c10f9a0632116c5eb04591de61be874e8eef2b24812428b95923d62115c6710eb201b42f58ac9051608aa0f2c1e503c216ca3b9c48b1e151dbe08b8b0c8ecf227c397cab718bd1cae7968de28e4f0c2404e857114d10c261848fb28e4b148462087371e3d1b6e46a8c5e8d8b013485e43418ade0d0464c46c39cca148425746bd853a2d92261c733098619b235bc40d1591176e0f383dc8b9317242ed8c2e8b93263c2e48a1e8d0f1a2c7974415814e0bbc42642ed8bf20bb420a4683a14e3d9a33dcb2f0b390b1616285a28ceb174c4c0466ba1d208f2332c5610d262e6c2e58c0c8a033ce428046598d163cbc4114631842618be078837a8c3f01a453045c39dc22f4a2b4c0fb0e3d140687a8a2684ef28bc5bf8a1881931bdc06442118c92191c02d413384221c444df853b14061ad413b891d10062104446861d1b3a18844f2863f086210bc0998745052e237446f8bf110d2140427384c906fa0caa280c4830a8615a406080bf0a02170a2b4c329065603a41be42118a76159c2b48b9b11b2) (ReplayFast.packedGroup 6 0x59c23b8691029911ae0da800b14060b8c22cc2350dfd06d60058a0306260ed488e8b93068e0a4417188db11b223843fa8afd10061e1c5bb82b90dfe0c8c67883b9041a0edc0da80e7046604240408afa8893174c4fe4433801635ba201c9fd0ba227621e2c559162e350c3bd4397884612bc256809d014a2d24206857320b50d365b98b1d06ba2c840d682bf0de20a4c26784cd0f12038423783c4862310344bc42d593ea123c456424589fa01c2121c03713d108e60058a03046b178c4ec41f98ca2439a09dc8b702760eec4ce40eb91c21e1c29f401f803e07e4510401f834e0abc1da8ee1003e1fcc45b83b2803f069c77080eb0c6e007c509816105c20abc26f83b5203611c411a88b7144621e411c89ef097228243ab8743068a243c75642398e221d041a2890f057e00b42c6423588aa0b8423888b70fe621e40b0891106ba195c15b890f057e0a4c14a858d01de022414d83f713bd07e600f82e11426137c1da891101fe1d445048a2309ca13e427d800b046a1fc43f987f5100220644668a4911f218dc07d816b03f218a43898e3b0f6e26e46c9807f19e20e5c0634235803e1d4451183b501fe2824272800b034e0abc80d82d501f62d44075c01f09be284c0b082e1034e0abc1da80eb123e233411c87f3116e1c841d9823484730584170890f185625b411aca210ea2288a075ca13068a0d741a38a2313721d443888a21185630943308740803f284c0b082e1034e0abc1da8911143e1724136801f089a03ac51086ff1dca22dc45e88c1144621e43f98ae70f0e294480d884903861c4411a80f1008620b411c8c2b1b321bbc2ae841d0b0e100a11cc1a705c2058422686ff116e1fcc460878710f2294445e8ae7109208d47728238846b0ed411a42398c6e0d2c51140eb943e069c2e482e109be0ed407f8a090a8203ac31b864b0c721ae45118a1d0e1a1d041a285a5170d03ae2418541089a09b40b082e1034e0ed448880eb01e20d64021882d0472206c45183bd189209141ce834c84730584170887b0fea313c6cc84a70b0503ae5c3891f1035007e50f826d1426069c2e4816105c2137c1da801f04861fdc43e8bf115ce2fa43638c17143a08e431b864b08aa193c511870d0e821aec1a28b870d2e0e740758d828487007c50f826d1426069c2e4816105c20abc26f83b52036090c364831111460fd443d858b0dde161c15d826113dd090e0b082e1034e137c1da86370c9611543278a230e22090c45187d710921d041a28235846a10ca121c26d02c20b840d384df0d8e305c22a864f048510ce4888b87057e04dc073818f0f9a0222121c637076a1d0435d8345048a2e1c15f8697073a164a00fca1f04da284c0d385c902c20b8415784df076a206c40e881710f61f5c3fa8bf1156e2fa442481c320361b1c60b8a1d04861c5431b864b08aa193c5118741068a0afc34b80ef1296007a1ffc42b09d213321f9cca109763332199c333187d0fae143903c87a31d8c2fc82871f32396a1e5c12d0f522dcc46687f506ba0f14003829301320ae21e2cb73118e20843a4839d21a60d7409681c10f660e4426783a701be0f0e14a80c485ab0a9430f87171c72330c16a43c18e5e231a135c94b164e06fa04dc5790aee026c755402984d600a21d4c1fd1fcd0e4e02690b6859f18b475786e6824f049c05b40b9817203fe07f8bb680ab0f7402a40b981722c941674307956e20843a490d3164e133c08683a2817302e438d83930a520bc41838e3485e30bc414e871b006a2c241e2876a87270ea438d8bb707261daa1d4c0b90e3614a45ea8e34874f020407080c48613235c19c426384c6150a180c75f1b5902e61678b2501721c6c2948de881730b3c187849b0a061c2420985f7001602e450642cf89361c6c86180aa81730b3c4cf871b0d6a02e43b589c908ce37a45038a9d0e0a261a167c71b0d6a3e9405cc3a7017213cc2fd830081730e9c18488cd108e21ec18184eb091e1ad44ed849b0e3637a45038a470bb2192c254858f01222afc5828157006a0b3c1e880b8874f13ac35a89db0e36267c1d38de9140e0ffc8208986874f13cc2fd8393801a37bc560430989d61c7c3258a0717ba282c2b786371e7e0c06885898683e7351408741d98d6e12b20a3c4310856078430840d181a20cf2087c14713ce043c0ec412d9296434c0ff410f83e604b401a8b090ebe043a0f9c12d06020a940f98bb686030bf4096803505ae0b645cf8b0c85ab0354050806a84c711b413142c387a61632131c1bf1075051e0a3812da08232a42fe8d8d145a288c0968e6d1435051e5db81471f8607ce7ce875d1ee5051e17e812d053a029c5fd814716b504b62d089e7025a07664fb8701199d04b60f98cab03e63fc401a812d0dee2a8418783c4825b07cc2798bbd0bda04b42058418825b17b451681f31806076409684ad196a168c23d8bb509e907665118a1113ce3fc44c98a290ece29ac17b90011c6e301431b859703b107ce51689e713aa1c04508876b0e0637f42fd8d8d132636c444f8ab71ca107c63838f950e05076620584230d8a29a20d2cc95001906463ef81fe82a70a1c2f986e8805f33ec0a981910e66351c017419182a60dfc38687411882064410e83011aa906460a9837f0e1a1d046208ea303221be4712862d0c663f941f5806b03e20b0c258419182a6)))) (q (q (ReplayFast.packedGroup 6 0x93e08d839d077109260108023057d090e56089be847310c42158610845f0a0c117407b82c230ac06c82b701da01ea0bac4b302ea10342cd8946846b15f44ba41f785de0a745a180a31a4d03ae1cc80eb1725070e2f281c2836b15c488a413b8e822cc40fb8c40825f0a5414d40e78d4a1d12009cf170025031e24083e2802b148c00a40459fca14e2005c00b01cd00de34986ef0b55005e371854b0dc9002e00b89c7027608d401b8a4d02760a940058a031e4a0b744c281a3089100de11c80c70016280c5028037002e271c37f88b715aa267452486370276293455c812f223a06d4152804505ba061c0d1824f13fa3e5c7798c9718ba27fa11cc13b210906d6152871513fe1a6c0bf89fc818f04ec06381b483632f6437f40c78362005c4e380c71c8626ca0d8c017138e04ec0d882359366031c0dad085133906c65008017149a04ec15282dd0016280c0d1824f032e27f472a86930b963f4209dca4d002e271c12a83af1366031c731899c825f002c5ff8a02808b06d4022410996d21bd486e40458d161d1446d8afd008a002c50180370dfe29343558402808b1a2c0058a03149a095c0848c591571005e0058a03002e1a2c0228a01006e08d455c410984722802022c017021204bc502804509be00dc3b1868b0016280c151813b157104be36787630cee2c0c564812f036106d612c8f86808b00dc00b81090d9a1b3c31b87630016280c5e9813b0aaa01140d8c4d914f60f6209dc109002e002c501812f02521a0487484328213276409d800b140627ec2ee80170d16042209dc763002e1a2c0058a030e72267409d85c10bd217444c289fd050e092487486eb140a04a436a89b3000623643a3839515e504ee00b868b0016280c084c0371571005e39c899d0016280c78b8017140204ec50281b102120f444c281b513fe197c2b7824313fa174c13d88b7000626cc38a8b310c56235c01c833d1f7a28f42d141b59e2e005c50081b102120f444c2800b140606d412189fd0ba609ec0da824313fa1cbc45a42439e2e005c50081b102120f444c2813b140a1d8c39c899d0016280c2f58f5d0dc21b8c244828513b2013c2f481411366032c1848d20836b3c5c00b8a010ec606c40848681025e0f6413f8a4c821304ec502853b13f606d44ec8243021227fa121c739133a04ec5028f17002e28044fd81b504f622dc00189b303621d8c38a824316620ccc0fe81f7091201ac02780cb20210cce598871500161b8437382870c0615d43158039067a0fbc7de42438e72267478b8017140204ec50281b513b209ec45b8ad5036223e443c87630a76241431b8c830e421c7c09783d9050e26140b08d7b1b7e18ba0dac00b036a280a0d8c13b140a005c5008739133a06c42448eef1366000c45b824304f700dc00586ff1405090e00b8a0113b23c5c0058a030bd209ea0d8c345002e28043b181b10c6e011412189fb1e661a02121c01714023c5c121827ba0922612121c13b140a00dc0058a030e7226742ef90c883630d1400b8a010276281401b87630016280c37086e70b820f3429684df0aa904ee78b801714021d8c0d882430276153436c83d8848706c400b8a010ec60ccc23587428363005c500876315921474244867703621b9a09dc4890ec63ad43bb86df1789005e0058a030d6a04ec502824304f61c4445d90f71e92005c55c427b84f6005e09d8a050eb6005c39c899d0016280c172898508ee324a13dc9b30d6a1ce44ce814304861ad40058a031e9209ec87b8ab884f7090c4ff813b140a3c5c0058a0311763cbc37b8b6b13fa061c2e58a3b156a2de2121c13b1156281209dc2430e72241422c88b502762adc13d89b287af07f4526403983fa00e4035427b8e2a1d14349886113f9090e4ff8c8b08b1005e35a800b140611cc13d8a0508b222f45f883d70e7209ec502890508b204ec4d980170aa2090c35a87150aea123423090ec8487002c501803708e627f445386930b9627ec11d86370c7627fc38a856f0c56115c21f84230485116601b8458802f09ec0058a03140a11cc35a88bd17e2005c1ebc9ff1e9218ec11a86be802f0f5c4fe827b140a1ce4482813b136622dc56a8f170aea11ec3908345094e04bc094801708c2425a00bc715009e23ac0fb843f002e0ce2253c00b140609ec50288b715aa1c841a288bd17e211cc78b83d904ba08d4364447b8aea1c5435a863716e218aa1ebc00b140609ec5028739120a04ec4d988bd17e211cc78b88a70d26172c4fd86bf0d8e18dc31d825d13fe1c542b7862b0c5a115c0fb8eef18d6013a13dc75b0d6a3c5c39c899d05ea04c474483d706de26cc0a1827b149911de3ad85190a3e30fc28e838121f511660058459140511ae7998b028213156c0058a03006e1bfc45b887913f638ac56a890513fe03ec2b48b7f021239ba219c9fb0b8a27f2119c65500e104265ba863080eb28ec45a8ab7177d00de16f810901ce00dc4f48233138e01d4098803515fd01d6084829d01ce00dc03a89e88467002c50182e7130a0a7403a41b58bba27620a6cb270b5d04264ce80e70016280c172898505c638cc4e340c7876a0c4c88e80c681cf10cc4fc40c7868e002c50182e308d623043c383b9052222dc3f982b901ce06d452283b7041a2ddc4018905064633c409c8109010208cc54680c70f6a1edc3e3816b0306) (ReplayFast.packedGroup 6 0xcce2bd833280030a4c000424b882e092a295c7111c7d1316262852a8a73131438c4527898a14e226ec4c50a4d10fe262843e8017137400540d581aa002a286c50d0015145628a800a819f033c00540d381a6002a287c50f001510de21b800a8a27144c00545378a6e002a299c533001514c6298800a8a17142c00545078a0e002a21ec43d001510ee21d800a8b4b1c3c00545a18e2e002a2cfc7130015166e2e6863b0b2d04ce38781328b2f1a3436d40018002167a125c57b0495164e71185b088fb302c23e458989ca3a722c3c04b183d160e1718a508afb0bd48934563a0b20bea01cc715007115462fc87c482eb2d140ba43ff891e0ffa145c04d05150fe601283f8860b0c1439a454d804a158a1b8c04d06e10b1e38a82c68a970a947cb45418aea38b2155c715205908d638a8234802b0aac00a42a18ae60a8229fd0e105e114a683b833e8a3f21cc12f433186620c2228ed01f0485145e67383088a233f3412145039c8e0bea27accdb068113ce51a82a889c70fa47a7431d863a0d0226bc2df21b2339226ad0e90961130e67482e321a912e676a876f08f50fbe26d87450e1a1a2c6114259949a065c618847b04a2096437c86f71e5a0fbc31a40b7932e129c4398ce505be269425c800b19d22934750819718623a4c3a2847b072a26547f588d9051e2cf440180b7199512e62988ce8896317cc58886f91df5129e4d582fb05c62752240ce670d66096416e447b85f20b620bfc6f902fd1186181825f0682173c2304013802637b216ac01305a909de00982768433004c10c4133802604ca23bc0131a9507ee00981fa88d7004c8724467802641fa230c013105111660098c1888af004c657444980264202222c01320a910ae009905287db004c63043e380263b120b6c01302d90f860098fb8879b004c7be43cb80263a321a4c013069100ae009802a8683004c4c8433f8026283a18cc01312390c3e00989d2861b004c3b643098026289a181c01314550c06009876485fb004c3b442fb802628ba17bc01313c90bc600989f48553004c4d4427b8026181212fc0131441096e0098a1883e7004c30341f18026180a0dec0131465069668583ab15a10626009825e82a3252c86981be821f26ac272899e81ff3b841d940d1802628bc4e08a1b20da264a063c309018902e60528ce0816f131c19240b5854a0b72055c013145e289c50c8c61119502a60098c57144d022e14a8238810b3ef406840398c5a00e4315406183fa0ebc1f64055810a10c42158054808b004c48e89bf144e030c05f823880770a940a88f5705b9004e01d8013008a0c0c38480a720120cfc01a81d31065011601d8013182200ec0098e45008a14a4055404581fe004c054810f17aa0bc2009cfc3008a07cc03080b9011600ec3b0801315c23eba022c01300763f0c56081890089022e0458a910025022e0308751021e02e44cd8013007606f401d8fc304f62b02030c01300763f0c5608c130e02022c38d80458076004c60987011f862b04006803b182617d4413401380762c940098fc3008a1c4c47d80610682135484a40618026298401d81f11a1602d2022c013007623ec33f830f0b2d004e01d830f00263fc418080448027096c29d801300760c3c56180c71f862b040d28fda808b031c0098fc31f5d004e12d800b00c200ec7e18ac105ee37845928709021e139402289a3143e000c24188650a86046405b8035039e004a022c25b007637840878b2505ee14ec0058b2f0552106403b804519761a4c00c83f11e2e22bc1e582d70dee3a3a12dc0ff00763f0c5608de115422c946f48ff11f59031e05c810f0153378401d406180763f0c56080a913ae02e408781f30ea201844f19123018e266412d89df0d2600344b090a307c5096e7e18ac1018e02a44eb80b903e6043c01d8189a0460032063c03b0152275c05c8e45021d02ae08780b91fb502a647e803b01fe276c17d8c11060639144f18709021e170405589df05661a4c7f889810e8a236c46c88dd17662fc40c480c70152002c272884115aa3f0c56088ef121602245588391099e0c6412d83dc815300ec181884d01521c241f085970e263312055c03b05f60c0c38485f501550bee07f803b13320bec3aa875f05fa1c247e18ac1003a434430942fd80760ed469c42fb9f862b044cc80ff00761c1c13dc30d003902d601d8fc31f5a2b02055c03b1f862b0455084d71f59022e08790af001900ee01d849b01fe02ac01d83cd0a5202d45ea82a91d321a4c13d403b811600ec29489ee807702d407f852911f6119c17e803b0c01022e04582fb016a03fc01d89f30d26119c73689ec88672694578898c88270f741ec4403a196278a1f1c55913b90f6631384e309a1079630e81e50c35026e37c809a807703fc01d43d1800623621e6c08b079a1d4407f89c91f862b0482090af17aa282420989eb140e002c2ac848f088a1d2c46d86f3219a1442045c0ff01150f3607f810f017227ac1e88b9d07990f4607f90c2864f030419343cd9f863d7a1e5c4b1009a43cc39340c99d9203221a6cfbd21250cce3158a3d087242d209dc71502750c263d8805a85473144743429b95aa318a0accc630e42267c1ae89c8817b2dcc1ae82e1118e1e2455b88210d3a0f2c26784cd069a04b405e843102b20d0a141c57b083109ee25b8e6d13b9)) (q (ReplayFast.packedGroup 6 0x3067b182a8817f16042d8842b008a1d6431b830900be00b43a184df05e22b6c38882430b4a19143218319017e0d4402d80c30d3a183c2fa83cf06fa2164060880b0655030e3ac874318820a1429080c30be63c32061c31915b61c44121835101120abc3ac874318820a1426f85a50612156c07b80c3100e200c44888d90c4210bc3bc40f795b616940f3831507223a92061c2430612030c2178a791126224441c88dd09a20c5c3a740c38632022402d8243061216041be832b018603040df8231040a04d41c8823914f2444c26640bf8eb218dc3a18c41050a148426f8adb0e22090c2d286450c86156c19f831901ee05141a0816102a60adc3fb87f11122200441085f7085e185405f415385be0f541ca80f4828b0c6424c80f481ef1a7430785f51b9a02fa016c2f115b61c4412185a50dee1d643228643067e0c641a2873106fe0aa414880f70d161a7430780bf101220e40168153068102fe1948323017e0df2016c1610c1a183c34f869d05221914321855b0bea139c038805b06fa07fc19380c1100a0f643fa802d028a06bc09b40f785220bc432286430ab60c6407a839f07420bdc788834102c2178401681b7100a215407b402d90f61fd42c6802d057906de14880bf063e05ac2d987ad0c42223c3fa81b682db2104446816d0996131c2fb416d9082200c07bc3290c2a079c1ec40f58e9e3a9446c849510060c942ed832281373c5c7a0405f8b0210ac2d882f1008a2b6c2d287590c6e017c3a18c41050a1364293405f8b0210ac2d882f1008a2b6c2d287590c6e149c034911f022e017c7e98e5a80bf07c47d483c719e501162c0842b05e218dc02285a50a1e1d0402f809b01ea12cc425800b022a03dc7428c81065e15fa04dc5a50a1e160404d80f5814e110425640a781ea002a04dc30f0b4a143c3a083450966212c005811501ee32042d2850f001602ec12183990e9223648008803013605b202fc5a50a1e1d0402f8eea811715e42bb809c80bf143c2d284af095a0176203809d165e15e47df40458b0210ac18486450c860cfc02280a700be0c3c1cd874d11b221044708787111a236c121830f05e20c2418c82a51eae078c154805d05be0b5a02ec7f50ab60004312816b01121edc1c8808b00b9078e152837516c9031e1c880888117022c379405d80ba18840f1839107b20f0c379405f814e1604215804504861c4419f830f06121914321855b063218dc101842f0e8a236c46c87f5111a188402f84df09ce1d0454c816b02960d1415487ad0fca07a400382930272026415e405f86121d1446c8841085e017c18c84cd09a2093c24b811d018d093e431847905ed080e05382f10612080c12f8c5f11b62ecc12782f68237047408d8086849f171c58c42038b0210ac02282430e220cfc18485b10c8a190c31c855b0c6e093c1898203061e0cfc08e874d11b6237c470887b10d21e1c2a1834b00c606643f6883f090e106c210858d02ae0c84154835b02c23dd21a5c1070a4d0c4e31b824f061e0c640a580710fda07fc083839d023643a43a688db11be238443d88690f0e11942a1841b084216340ab831306430dd414f897086270c3c154831b02c23eda127c711061e0c6426f84e70e822a64038834503fe041c1ce811b21d21d3418d881e814f1604215804504861c4419f830f061216c43228643063218dc345869d00261a7c30680a704060c4c26884df09ce1d243a08a9900e223841a2831b03fe1e1c127431390823402101c395054a16f460140a78612183434f80130d3a1a2c2c0842b008a090c388833f061e16c432286430c720c6405d80a7072a0e7442983cf03820aa418d87e900b6139c08e835b01c2080c266885510b21fd43c38ba512c9080e15283190722300c09a817f0405029e05d8711067e0bc431b874911b6236447087f510821e1c1898a991882029c1b84313861e0c64154831306370aa416f834909620d02189c0010c4a01c404481ff0722093c1a584cc808b0c3c2ec830f07320cfc18486450c860c64022884110061a7434f860f0c1a17d4273807103fe030426986f106550116446884110060c3c1cc833f06121914321855b06321d3446d80450c4217dc0f384e707b20c8418d85f105ed01164208803061e0e6419f83090c8a156c18c86150bf6386402284c906560a6414b8238808b0c3c1cc88030bf6210418984cf008a3a922fdc6f109960caa2fbc621099a079c24a84128beb1a7434f860d09a2030405f8086864f183c19383ce8be3190c32280890ab60c8c192861503ce0f741c883f707cd17b61cc85cf0bb323645c945cf8522200c420832319e201640f3849507b9011612182970089172e42085cb086213322e5c84110860f2414b83dc8b93420c51f45b186120c0c31c825a81370a741778efb013513a6184863b060513864cf891705510bfe37b8fc0815b0e54388824305221c3418485a501221bdc18c830f068e0bfc26f84ed09d2138419f84b918761dbc1a0823105b20d2405682b90fe21fcc400881919e20c8c63e80c109920784181805b0eae06fc1e7855508e61e8217fc71104860c3c1a382910e1a0c242d2848f0dee0c6425c82ff06821fd41a482b8813715b404d42559cc6095484242758986135c67289cd04b229344e78f230ac2270c1ca869b0ba230343a740378b9a00da105c20b04e9) (q (ReplayFast.packedGroup 6 0x72c56240af81fa05a40fa80fd002a10ac0cb806b0c6e05a43ab80c10e86046422b8205039a02bc7218c3c815f0894027847b024604040e381c9015d073631b8015023203f421581690eae1d0c22b8205032e01ac0608fa908f607340e78126832f03f400a842b0c6e05a43ab87430232080c22b8205032e18dc3ab80c108f508163ab825b04be0c3c1a081f107263bac5a18243097e0aa2101c0fd02d207d659784ac83cf138c5f140fd81fa10ac00a81d98a6a04d207ec0150c6e03f4178811902d21d5c3a18e4303af12b429a806b026a360412a8c3c81fb05a431b80150eae03f424785a50e7503f60b48637002a1d5c3a185a7023203f41bb8229070a08941218e410552096c23b819b06820f2c2f982f903ad066e684830e81fb18dc0b480150eae03043a181d90912013c07e810103ce066c78d82d88337066c1698d1083cf0b740cd8f1883b318dc0b480150eae03040ec86e70dd643a42dc811705b9076600a875702d2076413e8c0900d5076631b801502321d5c1448f0f0346105c45841b7891e0e643a788d910820ffc2e5416d8b42300a0b4c0150c6e151c2a281690a323b2c0b6842a82ef17ac7458d2082db0c24526853504f204d4375825f002617040fa4169802a15142a384df02320c3c184863705e214c45268535091e3c3c0b68c3f04f21b9c874825704be15840b4828f05b905b631b8f0f02320c2421582fb026a097c0098c5f03f6236488c82531e7505a63798855099e133405d860d1d4a0e541cc8243054a1c4454241358ada17ac3354119802a3c5c29a806b04fe185a07ac5a50a161cea02fc40f16c6419202bc5370cd500b602f82f0802b0624016825b061218dc07a801505f613a432486470232090c09a805702da17e420a800c80af097c17d816900ae0aa400188d91bee0e5440a4169801a1be437a8169036d05b603782fb0b3a10340b6800d1c4a441c1758cdc82db097c18c80570aa20aa406e800300e223646fb8b27070504d62f5806f0bd615b43358f2d00d2424c29c8144823337bc07a40bd8ae630b2037c5710816167200ac0f5005a096c19f8637017a0dbc2958d9b0eb2137c62080150606140409a8e8711b62ecc037817705ee06d424188630232027418580b280df11840c3806e826b1c44099c56d180502f607a8309005a096c19f8637048604d405e825f04560c0c280816d03b2080c68d863d0c7e04cc30a81e6840700b412d8637061203d409a80bd04be08ac28084ad07ea05b42188567092a1d141f388da83cf0c6442081e70265076612d856d0e820dfc1c08ac9081a16742d185ef02fa0064800416d8ada16943a08ac9081a12cc0538437200102f609a80f5005a096c31b80bd0b4a07643a040bd826a090c07a802d04b60c2431b8203067e0c2434d85610b4e04d412180f5017a0c6431b8adb0e820c0c74383450c7e18f454d816d11b1080e19f869b0dea317c46c84af095a0e5c73080a5081a1664006804f0aa20a2c18181dd026504d612180f5005a096c18480bd18822d141548637026a097c11581f700120d020fbc56d0bde31d209ac33f0a1e31041038b450552137c18c85610d3604d456d83030c7a2e6c46c8803108222342fb88430c2a10bc0b685fb06a20df209acc5f11b623645d986f50d36158419f850f1882081c291852109be04d4181855105ee2f7c1a04135911a210418c863d026618542fb40f5805a096c18480bd06320c3c09a82fb03ee097c0098c5f11b623645d980f50dea169438882430732080c26f8b451882148429182a9040e00741a385cf0aa218f418142038ac20e5c2e085aa81eb317c46c88030ac2096c07a8fc5048503d617d830f04b60c6431b839904062d14620850f0552081c1a380f5003a0c8c31e817703ba0c0c11785f90e49080e12d8423095e3cb453a809c83ef04d417d802d04b60c2431b856d03ee14ac388830d0bd621ac2ce41f783d20aa42b6830f063218dc121834703ee137c62085210a1e081c2f6863d060639042f582230b3a3c342058729200107de0f4863703ee1cec3a0830d187a390482684ae83ef07dc2d241e783ce104a0fbc4af0846027462381170a4d04d601680bd067e0c2418c863709d2192432381f709be1c7427284fb01121eac3e3849b0612096c20a82a90406097c2b08c5f11b623643fa86f30006090c36582bd0572055c1a482a5036a059c09a81e3813a078a101c71b05fa01b42f58d211e1a088c7ff41f78612191c32484e9061e00b412d849b017a0c6431b841505520fb45b988cd118e1fd455b81f7068217e462f825f0ada01b469085510b3a055c0b780dd08160af403f8475011107de1878b73118e2adc1a48b2102ae317c690825e82a714540a941e381aa023a05ec02d04b602fc17881e3061e1bc4147833f06120c6420a82a9177a12e414886fb0682090c2d0871105f6139405e41e9862207da0f1c189005a096c0f1824305220bd47d982a883c70a3c17a83a505ad05a617582ed09562b1c60381690e5506de1758cdd1e061a0a0d7c0130f11054e289804e828b14dc03540f79f364212061c5a50e7a1cec2898ac881831bdc39d402d805a02fe19f805f896e0bda022c5c705ed00b62c085b108560c24178804515b61bdc388824300be00b405f8291018102fe2c085b1008a0bc4215830900be00b456d86f7017e) (ReplayFast.packedGroup 6 0xee01d804900121a3c02e84bb1332088c55c405d9336088c64586fe8077012402e90a100760dd4347809d13863bb44c082e71571027625d837500122714776898305ce328c45a8ab703562cca02ec049013a12ec4e189dd080601741738e6b130102760048c6513da271402e82e71cd6260a02ec55b053e0dd41008a728093002406b403b8b920c1464f40098012027410f82a9061e017401d870d0cce34d42b7830d033a090c1488347073201245c988d910060c8c0ee86330c5a1b44037859d081a10fa024c19d00ba00ec2b786670e1a143c01982050816400201dc009043e0aa41878015061200ec12182910732012412f80130e961584697890311b61bcc05d842709961694287800a8093002401d8243043e0aa4187805d013a012416f82e121b20d02024c33f0ada0e64154834705ee012404f806d1c8217ac0ab848b07320d1c14882b71dea1fc412e8ab70fb21b9204fc015060614043a688db11ba1fd45f88c1d03522e2a024c399068e0a4433e8671188214045be40098012270c004809d21bd002605381390012027c02e8671043e027426181670fe222d437f85110b8201245bb416780ba2adc26d856f00ee0fba053c21f013a0174261809f0012081c45a8ab70e2219c43a4874502ce0e54345856f014e314431682ab1dd60de419681f6840f19c437f85c100de10620b3c167013a317c198416782ce027c6ae41f799b2321c2fc8264825f0a4c0974167813e087c04e84c300ba14a437f88b5156e059c0edc56f03b5059e5048c5f1415027e10f809d00ba15b4004867100da17ac03781670a2200340fb80bd0aa2310404f416780ba17ac338806f0e220d3209cc21f013a1382004c21f013a130c02e858109360c3469a852b04320e641128291068e0024103874911b6236447087f510061e1c5bb82b9041a33c419186250272059c04087c90f5e0262103c207141a2d1c4ed4225843e02746744219937626f44d7868f0bc62ae20f0c27d0dd1075e148839107ba1f8483e8088827719345c140a78e921d141ca868b027501760ce821f013a029c02e830f05ee0aa412d824303ae0b7c1708341059a097c2938b930b8e156408b88db12ae0b6a0ebc21f0552090c148830f068e027429381111f1e024457b82b880bb02740f0821f013a0674261805d03ae26644d78e4b1726236c1668afd1c4e07b682e86fe83af087c04e819d098612f402e40a7833a143c2d284af095a212c053405d939226d402e81b0833b1c4401d8c031d9a0a0a02eca070bba276a01dc05d0e22027460183f10a4e00ec7ab82ac80bb0274388850f095e12b405281ed00ba3baa0b8c219139105562bd84390c55035621d800b01a703540698ee2813b022c28c84ad171e390c05283e908322c0c0eb8b80811714645c78535095a0fa40358f2d013a067416e8251011601cc5de817102a9022e28c84ad07d23cb429a806b171e02740ce82dd09722cbc0f9808b2055088e1718274843f1af45a185211cc108661cc89b4841f1fe42c741ed8e7e07b43a04207936a124c3a54175a0f205d2102c2c50965080e2338bac83f7178417b41ed96060c320f2c1870796171c77941e1a1aa0c3a0e8c131043d073e0b481f7081a31047b441478c12005418c861b028e187202cc2f1091e182400a8319104a1bcc752889110aa0e8430e81e509da01620dbc3990e9e06dc46c81e1111a3f7a0e6cf5717dd072e2e38a82839317342cb41c79e2e1f9a0e2c16b10b906d662f825e81ab033c0cb8cd701a9065e2cf843d0af618aa0c5c57917f905a62b68be482cb150452640859c1215d42cf82350c5610f421d903300d63bbc042413f8d32062a091cc7909f61e42080cbb90a6103f63ad903d0e860a0461f40c18b3e18ac155843b009d017e34c826e80ab083c250820b1c560ff43f5855f02ca163a025c36b06da3c1200dc2af05ca0c7200ac637002a01542d884e905f6012c17885190036017c057c4230831017e28c8741015a15b48008c071c6e36240da401b8e22090c02f851906062e3c29a806b095a108c04881a3081a1ddc187801b05520d1c14880ad06820b846d48c7c815b1524797401b8036441415081ed1e09017e17b871104860c2428c830304be1734256840d0eee0c3c1cc8fa0809701542d880150c6e012c02f85b5015a2cbc13d85a303a2071416d405f80be02b620b8f2d17dd017e73c867a8097015400a84e905f60c242d886af0c6e126c1ca8f171eae090c18182f70bfe097c7978417015e0304187803501fa103c02581010b76398c154805f071202b42a78742820315b434a40fd85ee0c0c1a0826d0bfe097c20b8f2d0ada08642ce81570b760b6416f80fd068e0bbc15440fd876e206c3fa8c1d1cc60aa2057c303061e0d04136804d081e02ba060c303061e0d041368c3f16c602be10c815702f60aa41a38349209d015600a83090c6e04640b480fd015e030417d864901820bec12f830f06120c6452685310026317c46d88d917662b5442081f505e20b5424784eb18aa07ec1e484cd075e015488c813f048e094c7b685c1002d03061848013061e1d5c85082430732097c3a788db11b22ecc0fa87570e76169437a90a104861d0c16a829105522d0c86e83930b82127c5bc40af8c6e05a421580150eae1d0c07e8119032e1acc0578b43070a122437386e10512))))) (q (q (q (ReplayFast.packedGroup 6 0x3b1c164845b09b9057e5a2800906fe05d43a041478cce1c3400481cf005d04160898009020a0dfc35e813b81fe0a32082c1471aea051c08280ff027600341668823097a39b44ef413b828e04ec25e89ae828f041407f8a071416124c204899f0ab630ac4c382cd1cda282209dcdef001104de08383a2822703fc848410982260022082c0ff0012044c14640fd801222ec082800922521cb407e4105801204c445d86f50eb615542c38ae3091a3bfc7a285a303a62d3a07fc00911e603d67198008813f3c5c29a806b03463ca201bca4f090d0096166800c8047156c322815f0b15008601280210046397c4784009806e027c0048188814f223443c8b7b088e395a04fc03700120a3201bc009006e027c18782f101fe1c3407a8b6904b60aa40bc825f0276090c298848f15ca029a07fc009013e0bc418780ff04be004c298813b020a090a07fc09f006e0c2400482f10eae14c42478e43048605a416682a9068203fc0b3825a820b123c18485610732005418c81b71d4a1d3c276829705322364446814681ff156c0cd40f7854a073204fc037013e03d43868b69020a042409d80f7139627344d6899704ea15642e2829104b225fc0b08531091e11a425240f7806e027c08480f50e1a2da407b825901fd03de01b809f020a12ec084813b01ea1c345b486090eae22dc45e88b50fe6200c4438ab7129604dc73f8b2703fe1f7c4cc822301ee0e640aa40f78fe6117c43c89b714c617142ac80a3068a03dc0b08ed30ac905561488347080a2dda09bcd930e91042601b8179013d041607a870d16d200244e2899b044627b408289ef0b8a1bfc45a8ab71c862e4c4d84105801203d44f6870d16d2266c4e2815521d641bc4d840f58cc21d5c08280f481ef1fcc7a98842813f002453780370eae027c33880f503b2390c004810901ee123c25d8ccd0a3a1d2c46c89df133204dc28b419d937217444d74109806e027c0ec8e43001227bc6508e0d11b62bf40be89830212266c1118c530dfd05f61738774813f04ec298809f001203dc0be9075091e309425d819d035222dc80c89a519ee26ea0d4d0610dfd06764d1851f1372393c37f417d93da27bc4cd8ca10b8a088c5f98e0c82d32da484282ef05fd027e01b80091c8614c407b8a6f013e123c1668053076622dc45a8803156e05a450a89b713423f2c3a58347052233dc30c832282d31fcc24790710866156c2348aee813f24044f889ed1362266c4eb855b0732088c2ee86ff013e22dc34e869f0fe6200c67b8b7719e2056c15340f7806e390c07b41058e1a2da433087570012390c2b78a9f0e7605a461e8105187d05e638686610d4e15d431681698eae019c2518a6282cf19c42f5856d17c629342718b5e820b08a43198105087d05562ba86a70cc21c343ab8e09055630fc3a18eeb091243c40a4c5f3059d04ee721803682730a9476a83af149904de2b08cf681970d24053c2590681028e12c897c80f70964672403b877a253c1dc4037801200ec01b80a300f6443412c827a80f700ec0ed8037806e0c0c187803b04b6029c1cc824300f6097c3498e6c814f00dc12d80a304be0c0c34988b30e8d028e01b803b014e028c12c83cc814700ec38680a3026e032c5a141378e1a1cf42a38740814719b41c380a28197032c3568a4c819715d40aa8f36814f00ec03dcf5700f602767048a4c80f70a94386866d14ca0cf419d80cb206d017623f84550d9100de0048a6f001201741cc901f0076076c01b40498e1a300a01bc05d0732012401d800902921474233839b073a0e5401b84bb13ba04e445e82a504b24214573898119ca0b744cc826d02c233e201bc009013a0a9445b88bd18fe21e43f98887187e029c4cd822317de27b42c189d71202119c4f786230d4216b401b813b03fe06fc03d80710ef60d6c09b414980ba0e64004851d001200ec024805d07321a4c0a484bb1d9a277a0a4c70d136221844f740a786ea028c43a407d8a6601aa02ec0490076002403e8667014e1d1c46d8afd00ba12ec09c85c1193e2934704910c82731bfc17380ba80bb275c2f186ff05ce0172053c56f0cce1c3434586930c5618b47b88dc1043a052461f8033014e2af48498169058205f2053c9ef212605a4160832d1f5d01f6004803b014e2a5454b84bb00fa02ee12c8980814f2a5c04ec9ed00fa017612c89828077002428b803b013a017434780a7061e0bdc121874b11b623745d98bf1017617342f3825f015a0d0205dc01517420d040568bcb04bd029e00480a70b82172464f85e30ada270c4d7901311b61fd420b8a7f02ae05e45bb8998814f029c4e1901311b62bf405d86fe814f002444d868f0976027e70688db15fa1bfc173809e813b00ec004846700ba0274187801504860bc4224825b07321654664409d813a119c37f80a70976270c05dc2e705c626047358998814f1bfc4f689c500fa027e17189831cd6266a04ec8b5156e22dc43c90130d1e2ccc7e587711c19017600480d7060500ee004871100760bdc181805d0a6202742e6813304bd0276184830305ee0c3c152809d114622845d9909304be00dc16a409d854a1404181801517420d04849825f06060c24280809d11b62ecc5e5409d8e8e0e5476a405d80760024178830306120054233844904b6340c664403b8012145c02e8711007604cc64f405d88ce) (ReplayFast.packedGroup 6 0x244d580f71fd5025e00489ab00461bfc45a863701f62adc4cb853500d638243a483991329008e4d082cd12f6177c00486ff116e2b5443c83b5134e268447889ab12f623cc006899f1d66302c15283a5012e2f4c3908c6309f60d142d08367067a008c06780d31349025e00489ab0c6e03ec2ba86a70e2a021401c810f012b4294808404981e2162c5dd821306f500a6004804900520f8c01482f1017e01242338095012e00a4089c2a902030d2407ac2cd0681025e014825b00920c0c17882a9028e233443d80970596002415482fb06820f347da85a1054a29b41844097801200a412d82a905e201241818147119a211c43d82fb0c96123c27582f708ae36fc15a84a8812b012423380090052096c17d80490606192c17882a90632040440c88a111b203d418783ed14962abc466815b02c621ec42380951ba214bc0af40958716025427f8097022612a414a83fb0685025612280710b26100404a84a881eb0024014825b05520bc40248303028e233417d864b01ea358c22c414780120bec3258bb9028d057e0ff813f08da36d207ac87b01e9051e00482fb0c963f8c3908243068a16841d282a501ea3b3419d8877061207744458d9682030024014825b05f6012418182a910f22b540018a4b04860c3c07ac00905f621bc76683411f6a0c22014c28d001201240148fdb005227b44cd804913e614fc080800913ee266c56b89c50c96240429d88b9147222dc43c8ad51082000c2a988f90e4226c41b28c5b130635ec615837b00b61bb4377855d07a638441c6808b81b210d404084d280530024024808b01ea243450d89a1142e272c7938223028e06f4509852d0dfe13f445b88b515fa2b5455b8ef700522c9c22e4147942e415c0048a1b0dfe22dc56a8003005e3b344db40f58092022c57780f50976035c56b89c28117022c5778049025200240de86ff116e051c0a9c0031bde2d620a3c009037a1bfc45e88871b1a3922045ca9515de022c080c2cd0035022e02484670dfe22dc56a80f501ae192c08040498092022c0c440ab9bde26d2045c0490519019e353808480930024033808b04b60aa412f804905be0bdc22b85c70276032c055413b8ec604c45678a4c80930024045825b00ce097c17882a905f60c6417b84570b8e012418780ab04b214c41a084eb0b6d0126178825f0ab20aa43b1814702760d041f583451abe024415c87f1009220da0a3c29101f904ee2ac81611c02130443b849d106d044e1b284ff012e037a045c067011627b44f7899b0226088c094ce330035044e00489f70b8a240437f88b7117a22d456a8003110e2adc47c89b1164e04242d78def12962712084cc770a6104161b2852d01de0f92045c08b152903fe06780d39906034a045c06715de41d407a8abd01161bfc111900d0035022e45b80030976147483a8879102204e46f785310036022c4e140f580122e42045c4eb0dfe170c45b88bd116a195c56a8887156e2c9c4a58e830b5d019e03382f10552096c00482f705f60c641668341006a14c42f087c109d616dc1874067801214ec0458901133627b44fb806713ae177437f88b70aa6000c4f88ecd1361022e004808b15de019c25d809313ce277447e89810bbe058421288b710f22b543f981df11f22eac6bd8dc500b6153416140938be60592045c00915de12ec4f389dd0a2e03ec2ad8c2b059a2602033c223005a006a02cc5dd133100be00489cb143603ec524402d8ec60a1c179809309a90026017802d11e60022024c48f0a6100ce02c8308805b00b414e8033020a0622019c185001100b6004803301ea0414019802d01160aa400487590ce20124121829100ce0c2407f805984be004c2b0805880cf00243ac802f0e1a2a7c033846315910416004803301ea0a3207fc67100121d6409a85eb0ada2f8c57686f7186901266338008805b00246f7802f1d6600b4017804901fe401c017801b00120ed438d8e4b136e23d44be89bb1d36177c238855b157222dc45a8c2b0d3e1a7430687f310822adc3218749042e0e8c378810d09a503fe0198009058e00240198ea3005e30a2016c033005a0cfa07ecdef048500b6016800901eb2b6c061c6f71e2e1e32024c08b006700bc082830306820cfc07a80fd018600240dc817b02e60bac14e837f0e1a15bc019815f02a601240b340fd820a0cfc01783410606042407ac01506122e6c46e8bf114d60bda061c13b0e720022017c02f059a030c0048adb050e0c2c17f800915b61d641ea873103e9030e07a828d01ea0622049c129075a0f6a045c0090eb2169406186791606054c5ab402f8012022c0498105005e0c2407f8112805f002407e802f0596002207ec10505e203fc05f408b828e03f40a3800911560b3408281470612005412d80090eb60aa412f808b05e20bcc113824305220bdc0e585308117022c0a3c10502760424056825f0612005419f830303920bda09dc10502120c24082811384b60cfc181820305ed04260848189020b041408981e90275044e07f828d022603fc0a38109001200340b4801b205105a607f85c902d22ae20a3c10501fe051c32c874511b62ecc0ba81790e8a236c5d984bd13c20b345e589de82f3051c0048c9f03de15b40e7900107d219f434284ac82eb282c4ed85e3059a2f2c50441698d1e0cc20b3c00906fe1c34333856f0066)) (q (ReplayFast.packedGroup 6 0x1bb4377808b07a5019e16680091436000435a84670dfe22dc43c802303e6264c5f48a2900bf15d429a90fd0479014e2eb86ff116e2b544688c77117a2fc443c8e1115ae192c45c8e2309de052c03880890fda20f44158485189e36d4364816100bd00060299091001228b4011806713a20d7400084670dfe22dc56a80030e423e044de863700f9014e004805300ce000429882fd0121025637087a30c5502462f981450d560782029c00900ce000401180911436285c4e580950012286c02982fd028d014e0048a1b01f618dc4c4807d00a605044db40918012019c011802901222d4c516898f13a21bfc0b088b710f22b543f980788123002403380290002008c04882fd024203b40a3c63701f615d42cf86a70c5a18ac3d186b1059d04860008067001202447d340d1801234c2048c53b004600a424d809101a2014c077c6ff17a622dc43c8ad51c46292447c872112fe35ec31740d18c6e03ec2ba859f0d4e065c8004091801200a428380230a06264c7d180910ac6083c37783f504c20362048c00913aa008c06880290a0e18dc048807d9c1201f2048c0091f46140c37f88b710f2279c6fa89d50fe6248401490671452163432183f5096a024415d82950b09019e1668066813700247d34085855a01aa033c0010046019c50b8085001a37bc4db40858012262450d876313ba014c6b28141116e26dc56a80850e420d14098879d00f9021631b802101f5019e00483b50002008c014849b0136019c5a98a2d1232403c4c78a0d0dfe058445b88bd116a21e456a8ae7156e3ed447c80cf18f228940a580890fda20ac55587450d16021431b8d99083e313a033c09b001a00a4000802301a6019c076c05309361bfc5e988b710f22b5471188f90e42033c1b284f506f602240b084bd1056313a073d039189d019e31b80fb00ce1442069c00d00120162067cc0b1af6261a04dc0010a61017602a837a8043021429990fc80030b3400480230002286c010805d1396025652488cd15fa014c37f4081807a05741338d41057e0efc14a81211d9e026202ec0530012262450b8a1b0dfe05045e988b7136e139456a8a070e4200e61a2876302621e74526402180a6002450b8a1b01f61a9c2ba8637131200a437f8141116e2bf44db8ad500721c54315802113962dcc77b84df072a0a9474890428043002450d80fb0aea18dc50b86a7131205044db8715007238245268a0709ca0252000c0230052000401080530b4e126c37f8bd3116e139443c8ad50006388c52487210aa60d14018898712fa25fc4c7898d00831d8c2848a4c80632f4c27886ff116e21e471184ef15aa23e40a587ed0f9e292404d4021801200040118029145a140c4c98fa30ac61bfc10785570dde419c2ad855f0aba22dc1fa80d90d4e246c0488345008200844ea80d10e2a0aac1528525190a149a010c0090a061bfc45a8ab7116e200c4c983b500620082020c00907fa279a018c009069e3b344e04021801203b4490814b00b61f94407821b06d202043dc832b0e8e08fc0f54001804600a424d805d0062014c32a86570b4e1bfc45b88b511822bf443c8ad50fe621040018ab70f0e31dc010814b00e2016c3f687bb0f6200041ae8ef716e6252c1cd84e503fe2ae4237804102422592020c161174a0adc1d386f109a5000632b86550dfe22dc56a8c7702961fb43e788b5156e22f457387f3000225fa018c00900ba008c014849b145a140c4c98fa313aa1bfc06888b7117a22d445f88c110f21fcc4208ae7156e21a43c3894b01ce034c0678041023a015401840e788a61154225858d0dda1332069c00913aa264c28186370c8a39dc6ff8a29072a061c2ba86a70e2a397445840418dfe22d455b88b710821fcc02080cf06b62e9415b80e10de2133a067c00912421244002805a80830024490805500810176029805c817f195c37f88b715aa31dc32a814b0fda1f3c04dc8b5156e22f457387f3000101761da80230b4e1bfc45b88b510f22b543f98ab70042017463b86410cae1954001814b102622743a480e715e900060b0823704e606ec000818e80bb0024479800d00b337bc4e0405581de03c415f4041838a1412018d0d3097a098a011c009134226ac014849b0046192c45c8a39116e22f445a887915aa2fc455b872101e200c402080551fd62e6c76689a480ab00244d5864b0e42175c478886f132a015468a847d0e910156004886f132a33044d58355076a069c078864b11e216fc36480551331010600488b5156e22f45f888b715aa175c47889ab077613bc4ca886f132e381c6e8894b00e2057a018c0091356268401188b90c9628e445b8ad50e4203c445a8ab7117a2fc42eb88f112f600c44cb86d71c0e07e434b815100b500c60048029093626ac47889a1004625ec05f864b147222dc56a8721068a1ad402083011d660a942d083a5067600c404d4041801200a424d89ab11e226844bd80bf1172192c51c88b715aa1c8407888bd17e2175c29d899900ba010429e869700b1017645c80f1147222f44178bf10c96175c31785bf08a201740d9820e817f22e43258a39116e2b5439080f1116a2adc2eb8e110776433c277805906ce016c04bcdd1129606fa02cca39117a2b9c5f888b710f2175c10982690b1e1b240e1841d0f79008e4d0805919d2002437f88b715aa008c4d580970e42) (q (ReplayFast.packedGroup 6 0x22d455b88bd110e1564593895b116e35e443c8ad500be14ec24d805d00b2265c4d6855318ee273c2d781071dc60184526400f808e008400080490002268c4e6835d122214ec014849b15aa000c5bf88f914922dcc4dc8a1d0c6e195426f8715001e0dec29980ff01aa037477180c1009e1be47a88a84801f00044d189cd0d6a00a483a8ad511f22444524865518ee05ac3db800f113a022403887f306ba387c5bf8003108221e403c815b0722210c14a812f0dfe2ae445a86a5156e0314096842d09a5011e023801f0b8a1bfc45a8ab70e920e54824405f8cae1c84109858a80bb171437f88b5156e22dc02e83572155017656a88e9164e35e4029c37d0e91011e02388b7004200044d1801f0052000c02989b88083320c1b6804080a71d8c1f581d11ddd011e0008046809322dc023d0750dfd00c600487f310f215642e289210332070444c812f10863b7c1c8815b066a2a1a010c001003e002451185c504b2002437f80471179007e010805f000241ac45b8ad511f23b8443c8811116a2adc45e88870fe60124304853b0052126c00f8031114e256c6bc898f02c2014c47b8b7300b20172029c0290936000429d8ee100420124304805f20d622dc43c8ad50fe6204400f8031116a2adc0048029114e263c43c81611c020fd42ac8c2b0c6e000c5ac82a3030229342088d48806323e450f898b0c9622e40b08d7b00aa0dec02d8e1100fa014a00fc00120d622dc56a88f91dc221e440888c10f0e22d455b88bd110e2b9c0148031003e01fc4bf810906ba14bc0a6407f9af2256c35a8ad511f2000c3f9887902c201e44d6810900e21fac13981bb149a061c1d780b4803f27344c5801f16e500c683588b715aa23e47708879102214ec24d80310ab235e429a81f100ce18dc6418bd3150e1c8406e837b02b60ac407c40678ec63b8c7ad4031876a1ad4770906b116e21e4408849b131614c405f803080bf00840008ee111e2268c4bd86ff116e22f445a88791af2221c55b88c51f2623cc4cb853100b31bfc45a8ab704d6016c1b090aa80930084000853b0052126c02480fb184a3b848358c2b116e23b42a9898c809300047708ea11571011e44381a0804300240008a230ab23b84014906b0ac622dc45e88b5118221e43f98887156e1e1c02380211b1a3a52010c0090c12288c4c98fa31c02114c593895b135614ec24d86b5004227544a581991132196c1ac8080804300244d5899314463e8c70084530c121ad402c8009124200846968490808f00247c68ab880430d443d240018002008c014805f00ce00840d3804900fe022c2228a07121a1bfc45b88bd116a2b540018bf1156e234463c89b71a2a2774241804701ce2f4c5248b8909f21282045c0230002019c010804915ae28e445b8ad50006022c25e89af10de270a045c64b15ae3f7443789c880ff126c7c880090d6a3de456b85d7117228e406784f9116e22d427d887915aa000c55b910111a234540218835014e022a024c001088a0124077805f0042019c01186ff116e2b5400189b70a66425c31b8a4910de272a024c00900be03bc2cf85750a7600840d3806700021ad4011802909362b5c2eb864b117228e445b88bd116a21e456a8bf1156e4404468872100920d9431785bf088611446da86c90b1e1a2c34c869704ba082c0ab8ca50fd210f40df83d3020e01fc0358fbb033e0eac7f540ef8a760084033805f00021ad401180290936033c4868db7088a002435a8f790dfe2f4c11d88b7089a2b54468862f1f01033e00486b51ef22b5c2eb8a39116e21e400191010aa6022e04589ce804300840678f9081cf18dc3288ff5020e425a067c021004600040338b610dfe22dc56a88d110f2017c014849b0c9622e40678e230e4218bc1b28089105612f407340218012019c014805f00021ad4011849b0a76141c09085750b3e008421e800b0a6643f4035862b0c6a40840fe8c80804300242cf853b16c21bfc45b8ad511a21ad40a18021121a26dc2998fbd212e18dc5248bd30e42272c3178443027d0086004859f0a762d8437f88b715aa234443c86b50286192c45c8e2301de1c8431784431af625f40108fbd027f1a248198220824300245b086ff116e2b5446888790d6a00a424d8f791f0215a488083650c5e16fc228823b10da36da033c00900ce3e9a04dc009173628a204bc00913cd024600489d513823f240aa405f8002008c014849b00be024404b8f9115ae192c45c8a3909ca22dc4e48ad510de3f7204bcb610dfe384407688b710f22b5463b88d10136192c71190cf012e154c02d807d130d026e37f88bf10d222d455b88b701da2434503807109ca2ae414d813f0d7240d204bd0cf00a5024604d805f80021ad401184670dfe384445b88b515aa2adc033800318ee2344076805f012224344db805b10de025c4e5409180be000435a846700ce008c37f88b715aa000c43c853b0052126c56b864b1c461c842a98345059626b44e7871507ae152a045c86f1375017e03380010d6a119c011802903e6022c00086b503e6119c37f805f012103b632884ef17a5024645a8ab717362852045c6ff116e2b5446888791c2214ec24d864b1172014c71184ef0aa6017c045407d871a1bfc45b88791c4621040b08c2b1bea01f2045c6ff116e2b5463b88791c46016c1c68841131a21b461583f700fb) (ReplayFast.packedGroup 6 0xaa40238243000e190400f400b8002096c0058091013307ec1a040918002096c0058045059a097a045c047000623643a483950b21002e000825b0052002c12f8def00020094121400980121312044c009094d01fe00480b680fb002413b4079801211aa031c009056501860048de880bf00241f1405d8012401202ac0091f39013e0048f468093002417e404780120bea021c00913a900fe00489aa807b00244fb403b801228b201bc009144500be0048a10804f00244c9401380122702005c009067e0aa417d83190b4e002c00a83090026007c5d890450ab2302c63c814b0fca317c77988d9027a3caa00fc29100060d4c461888311b22abc5938b7912b634fc0ad877a80170cfc24d86091bde001e004855905520bec18c82430522000c1a9888311b22c9c4ad8d3f0382018c0ff87ab0fca001c3908459155e233446382090de620047a580e10d95001e1a982910cae001c63c84fb118e037c590880101c2411a003c6570465000600380011426002c50b8a3b116a2adc6d087448017001c00f8001142626840058a15078200ba005c0070002284c00588b703d9002e00480071436268400f89cb15aa2dcc524845509be1fcc304802900163c9c35a890d0212175410a8d8f057d007e00380011426007c7b0905d1571007e000800714264174004800b000e286c00089a10dfe22dc00189b7001f14d477180410a6a2934033806103e1002e0048007143600045098a0700163c9c00784e520ba14b2007c009000e286c0058f270002272c5038a1320ba002450d852d001e03ac01089b68017001c50380011426417400483b5000e286c35a80011426268448686ff116e22d445f8ad5156e21a463c8b2700162ae42728c6306c6317c35185d5089e047c2a1400b8012001c50d80010dfe268445b8003136e00a4005800f9ec22ae2005c5a1009e03fc80b40078012002c0008007037a37a46be86ff116e22d456a8ab7001e288c50f80030c96433c5ac87210b420d145cd8a1d028a07f42a5400f8012000400381bd00161bfc45b8879102222d455b88bd110e35f46f48b27001e0d7c4a5801f15aa23e463c85ae801f00240038001037a35f4007801f9b4e2ae2007c009037a1bfc0a988b6800f002c0008e27001e002c00080290b8a1bfc45b8879102200242e286ff116a2adc45e8887116e2b5443c8559000e26ac4cf899700be252c1c7814c800f002435a801f1422275400385c50dfe22d455b88bd110e256c593894b037e1fa40ff885111821e1c45b8879007a00fc1ad811d12ca2f0c55d865a800f171437f88b5156e22f4443895b164e252c0ff87a9116e1fcc43c849b000e3b7c7388e02800f171437f88b5156e22f4443895b164e252c0ff87a9116e1fcc24d8037000e026401340378b8a1bfc45a8ab7117a221c4ad8559164e07fc3d481c1117e22dc24d80370de21b2c06c83c4806f01c443c8843052a04bc2c983f908961e62018c0091f9237dc048401f8d6a00c424d801e8063171437f88b70fe62b5463c8365139214b401d816100a9007e2e286ff116e2b542ac887900be22d455b88bd110e2bf40a6801f13920e7477b401f8b8a1bfc45b8ad50ab221e402f8d79008620d404487ab116a2adc45e8887029a000c593884112962ae43a48c5f139e26b43458395021a314400f805d00f225fc0308144803f002400189ad054a1c544218049025e03fc1ef8e91011d003e007801f0062171437f88b70ab221e456a805f0002204445a8ab7117a221c420800b0052126c6bc8b271f2600dc63c814d0112010c0b587ab0f9a20d43a48c5f021a011c02e80791bce063461b4079892a139421a84d080bb1bc436580d8808f171437f88b70ab222d455b88430e920e54023404f8b42143433180d4809313941834047851e1e3201bc5c50dfe22dc00180aa8063003c00f85c500161bfc45b887915aa000440888bf10d222d455b8841076a1ad44cf8d79164e011c018890b09f6265460d85690e461c541a280e301d200dc07f9010806f13ec24a84d10a8610d425e8036808f002c4cf801f0b8a000437f88b710f2204445a8ad50ab2003c1da8843051e00c448584fb132a15a43918715068a35b407f8f12806317142ac86ff116e21e456a805f116a2adc45e8887029a34fc55c89951d4200246bc85c506ce14b40878021828a03fc050401f801e000402480011346000c6f789b8801f002400080291356003c62d80091382002451185c50dfe22d455b88bd110e2c9c4ad8d3f030622dc00f81a70d6a126c01086090062379c1e24031892a00c2010c0091446317c514401f8012288c2e286ff116e156467b8c5b1381003e069800b801214ec00080290936007c0d38021001606f46be86ff116e21e44088047009e00ec00788f6809f156437f88b715aa23e443c864b1172334c57c87211776056c07880c70c5d003e0de86ff116e002400740478012287c0de86ff116e2b5c47b800f80062d648058a4c8017008400f80010052011c00785c50dfe22dc43c88110b8a1bfc45a8ab7116e1ad40d3853b0936013c283803b132e000c2a989ad139e168429980ff001610f43a4806b1f7a0ea201dc5c50dfe22d455b88bd110e256c45b8d790ab221e456a805f11821e1c02e810b073a0194081803a80bb1714593895b029a018c1b087ed048214b2027c5c50dfe)))) (q (q (ReplayFast.packedGroup 6 0x8601080278a6a0012010c027008e0aa4121800311b20124005800500720aa4148802f11e617e4010402f800a1d8c00582a9008e000c441825f015e014c2e0802f15760c22017c51b0d023b2c3b18ee300ad00860108032804f00140058045005e00fc01b80970ba2004c37f88b7116a1fcc4018ab722122c9c01380430062252c0c84027806e025c2e886ff116e009c25d8040804f004c01b80970ba21bfc45a8ab700ca17e401387b90e9100be02284df000a00bc4d18995133217445e9909b1aae18dc4cb89a50ec63b8c25d899b1d96015e2a28428805f011426f8005001600bc7f58fab0a5a231c2e08ab7033a06b40ab8e7900ce023402b84da80cf146c540402f89be00bc14883531ac6037a032c76300a7146c7658681050a1514375402f8ec6137c00589b9135e14742e8851b1d961bfc2968681050a0d1401780e51aa1011601c800b0b021ad4029806711e200fc4d189951332265c2e883990dfe426c45b88b5118201942778ad5156e1e1c0228e7a80cf014c03380370086004c04b85d10361019e029800503ea147400188b711b21bfc04685d100ae270c666874a80af000c45b86ff0ba2174c05d405380a626640fa903e80a7002c0298097015e00f625d803c80a7001400581f50a3a000c45b88d90dfe170401083f30e8901463548cec80932e4c18740459cee37dc2ea40398a620012017c8b7116a000c55b89b918be26ea010c65f00cd00160028189000a0cfc028804709ca002c01085eb0ada01b401783ed009201e43458052805f0cfc02383b5059a00340228309023222bc14d869d0d3e23643a481370269007e2d08132800b0a340288039005e267c00f89c906ba2424010800b13b6015c4c380450bd23594505852d116e22d42788ad5156e0014108815880af002c010801f0092015c2f5806d0ada154406d806b082e3ef484980c9032a05bc75e833715b1015e00f8039005e267c4da81710006340201cc28d00720342029cf2f1d4e1dca01cc00b004201b4028801f009217ac2b680db091600e485f868b115e18dc0bb8fd6807313942f5856d00a617ac036856d0aa238bc03584171f7a424c06480bd0072062a029cfeb0f121a2c58840518016014401040398d162cea00fc28d00720034005801f004101462f5856d00ad011611688d7196d007e01a806d0bd615b4288801f1dde40cc43585a10a4e045409283390162235c0528a8080730a3400580210ada01b42a8830b025602940594021804200e40c44041807a000c4d84039851a00860058021008e0aa419f8041001a090c02283ed054a011c01c8bf909ca06ba022c02100160aa4020800d01f90106020830f001e090c187825f008e016c015c5f90cbe16a4037840d0055003e0078046808337bc12180470006236412f804118be0c22020c5f90cbe01bc0454039854a16846018ffb0ae2078a010c021001a14440208039141214a46ab8a0a807314440208039116a2adc19884bd18be277a020c083001500e637f84bd09ea174c4ef402b9f7a17e42b7865f0aa202f40668ec9011d008600585f908320fa400fc051196a3e12005c00b000e000412d82cd0131002e0008045000f0004003800b008e0aa4187800f048603dc000804704b60aa4005830f001e090c003801f068225b400a87151cf2300a00fc047001e04e4121400f80061762005c001000e14ec154825b008e0c64014849b00160c242a988d9001e2e6c181400f80520004154800704b6011c00a800f003e090c166834102c200e4557401f80020aa412d804706a62abc0b080f4801f126c15483190a76011c184855311b206d2005c0010016017c76682cb0799002e007800700020aa412d85310016090c020809d04b60084005c609008e0c641a9800b155e097c0b080930681002e2ac829100060d4c5e7888311b22abc46688c7164e256c0b1815b10f61bcc400800b1776014a007c00700020aa412d80470c6e192c181800f01260d0400f809d0485007e001802b1a01003e0038001008e096c32583030a62195432b86090552097c2ac801f001e0aa4023831904860f8414881ad119a231c0ad86f31002014e24a81d6803f096c12f80470c960c0c32a8657063213c400f8021801e090a00fc00311b22c9c029400b85222f841c882a70325001e000825b0016001c02f830f05520c0c0238a9d01e9001e003800b0092000402383ed0552096c00f80210002096c0058007003e0c3c5c9824300fa021404c407d8b4e170430581fb0795008646c8ad5000601f43908243061218dc010400780160124000804707da0cfc15480070122236404a409184b6011c56a800300fa090c0488308812b000419f800b0092001c18782a904b6011c5c98243012200544b68341010b17cc3a48745072a1a2c702818b082e1bd40bf808481230c3c02380210c6e25b4875834080431c5435385751c1218ac04a87a30291001e0008047061e0aa412d80290936097c003802100b7005418483c11491008602383ed061e0aa402d88d915aa2dcc272802080b71ad41878047164e252c02d896d14922abc1a088cd11a6058c5d9878712b606fc3f482711b3e0e541528ed480b70c3c02383190caa195c31b894b164e39fc3a28151023607fc345805b0122048c46984730f0e32ca048c8f9181631e4038404584b6007e022825e800f) (q (ReplayFast.packedGroup 5 0x37bc1e6401b804e090a006c2f70b36020c18440098012027c00d800d1bde144200dc2cd0011005e4688c791a2a07fc4898070802338440768086801337bc0028009002e0152004c0110012007409489a28023006c00880090cca269412c88f2803700740128c5b0035009600e82e5002200243498665004a009e0018d1a804b028c4dd401d9bde0074002802189e6376455c401d802201d44dc8003116e393437f4011800a269c00b8def0021005e7198008802b001406b4011943e26f44c785d3028100260048005002200545048a0b0cca283200ac005097a0cc44ef866513c50046002828d0186106405c8669049500260028061097a018a002c0050012169c0088089002e0aa4187831b06921a2c35390e906820f2c00a8da507623aa41214017800a004426b8008802300140048011005a1d8c16f8131159e00d4093806a8023002400280110986044a008c0110012009407e4011800a0024166801b001a40a2004c005001200441548017061e032c0184017800a0b7c09d4011800a0b7c004813b001701ec111807e80130024005833f04be0aa402380050022005c1a4830f0682162401882430056062200bc33f008e0ed46f78243003a377400181a7073e0e8446c82e9164e06fc3fd401180220622004c00b05520014014825b05be004429380690222045c05987e705ae0b6c6868cf3014a1bdc152814f034e0bdc03b800903ca01348798ec70611004602382df028a00441a4830f06823a4c59784ad0486137c74e40119bde0694121400b851a001426182df1bde071c78b82d71e5a02e400581450afa01ac0048287009e3002005c4c31a16069400d8994800b002c0108005002214d400585eb0ada43a40358b6d082e38bc126800b0bd615b400b8673081e356a00bc00b0bd6079c37240118a6a17ac2b6806b049a43a40088016804300140058021004e0aa4017830f00621c542b7865f00a22932018c25f00b6011a017cdef0041009e0138021005e268c4cc85d1207e1bfc45e8887134600140058045203900be0178039006600c401b89cd13be262c1ae85e90a5a137c27581f513dd00c6019802f004200e4002800b0062025c020803c808b197c38a8ee3008a08d47808f0506663b22018c53b008200c4275856b06ba14b425d8674808b15bc77182aa808301cc00882a503ea2fe42408a4d0a8a151c75c4033804204e40024031938a24044c1835d0ba605f429688b7116a230427787f3156e1e1c73f894b01020162017c0050a6a0084002800b0062025c017803c80630084002800b0ec604c4035827f0f3a0dcc1a28b1f09ee170476d402f80961d8c098879d00d5) (ReplayFast.packedGroup 4 0x1fcc55b878711a209242978dd10021000e005800500060b342e44003800a0024111800b001e00341ae86ff0a5a22dc57e84e500063bdc50689bd072a0a945f7400f8016002411180010ada005c00785e502da005400cc2cd001500560028f42801f003c00a4017801e002c006835d0012088c000856d0dfe14b445b800302da14c402e400f8012088c000800b000a003c2e490d915b202b4168859f14d9003e00580090446000400f849b001a0d7400286ff0a5a22dc45a88c115fa2b543f9800311922adc3c38249137a1944329863b1dee37442978fc7002e167c536837b051e0412006c009000a274400680090446001437f88b7000626b400088b5156e020c6dd400d8bc6270a005c00b000a0c0c12f869300be002418782a9001a23643a58243010600c2006c009061e0aa4023800515aa000c5248243010613a2005c00d0012002c00280210012088c00c80090446006a006c005003a017c19f825f00120c3c1548005001e090c0068302803b007400484c30033000420c8bbd165e0064012401d8012130c00dc005193e1bfc45a8ab7000a002407982a509710026002801b001238cc00e401b8036001400482cd00390096002827b1ab5006e004825f000a017c002800906061a4c1548047003600140048303067e00360068046803b))) (q (ReplayFast.packedGroup 3 0x1428080a880070004154804700163cbc56c800d0d160e5412183d10e8d0006005800909ae000400289a70006178c4cc40038dfe22d455b8001000625ec008800b117a2fc4766800e802300040048ebe801f001400089a70012265c01f8ec11bae0752001c00b0002008c37f88b5156e000400580091e5e00343458dd4800300241118005000600ec00080970bc61bfc45a8ab7000a00ec00780830135003e00480430016001400980550d0e1d2a006cf2f18862b62001c00904460004005800f000a000c00685c90bc63cbc56c868b072a310c3a383d1135d0036006835d0012088c37f852d116e22d446084f115aa) (q (ReplayFast.packedGroup 1 0x2001c73900030024005800105520404000800500060c0c00c83410bce0bda001c007000a000400183cd001a002c15287152125003600080470012) (ReplayFast.packedGroup 0 0x18001000a3d5c003400185de0002003c001053a3e6c16b4005a10a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456280 : (runProg 6 (evenMask 217) (s2456280,get4 s2456280 0) p2456280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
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
  intro h44 h58 h59 h61 h63 h64 h76 h91 h100 h105 h107 h122 h127
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u107 (R u91 (R u76 Z510 76) 91) 107)
  have u12 := (R u76 Z527 76)
  have u27 := (R u91 Z1322 91)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u111 := (R (R (R u107 (R (R Z2219 u75 75) u105 105) 107) u108 108) u123 123)
  have u99 := (R (R (R u107 (R (R Z2220 u75 75) u105 105) 107) u108 108) u123 123)
  have u47 := (R u111 Z2382 111)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u35 := (R u99 Z1746 99)
  have u103 := (R u111 (R u99 (R u71 Z2002 71) 99) 111)
  have good : Claims4 f s2456280 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1051 u69 69),Z4136,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1710,(R Z2696 u100 100)⟩,⟨⟨(R u1 Z373 1),Z3784,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1200,Z2025,Z2801⟩,⟨⟨(R u70 Z676 70),Z3917,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u76 Z1413 76),Z2351,Z3096⟩,⟨⟨Z895,(R Z4036 u100 100),Z895,Z895⟩,Z1522,Z2541,Z3331⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3620,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u70 Z1093 70),Z4155,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u44 Z1816 44),(R Z2726 u61 61)⟩,⟨⟨Z457,Z3827,Z457,Z457⟩,(R u121 Z1251 121),Z2126,(R u63 Z2823 63)⟩,⟨⟨(R Z761 u12 12),Z3935,(R Z761 u12 12),(R Z761 u12 12)⟩,Z1445,Z2372,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u91 Z939 91),Z4056,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u63 Z1550 63),(R Z2591 u122 122),Z3386⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3701,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1127 7),(R (R Z1901 u69 69) u103 103),Z2758⟩,⟨⟨Z596,Z3864,Z596,Z596⟩,Z1300,(R u44 (R (R Z2247 u12 12) u43 43) 44),(R Z2881 u64 64)⟩,⟨⟨(R u1 Z808 1),Z3973,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1479,Z2450,(R Z3209 u122 122)⟩,⟨⟨Z976,Z4088,Z976,Z976⟩,Z1615,Z2647,Z3481⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3756,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1168,(R u70 Z1947 70),Z2781⟩,⟨⟨(R u6 Z638 6),Z3886,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1386,Z2330,Z2906⟩,⟨⟨Z860,Z4000,Z860,Z860⟩,Z1497,(R u57 Z2499 57),Z3309⟩,⟨⟨Z1013,(R Z4108 u100 100),Z1013,Z1013⟩,(R u1 Z1647 1),Z2663,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3595,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u6 Z1063 6),Z4141,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1725,Z2700⟩,⟨⟨(R u65 Z399 65),Z3792,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1210,Z2051,Z2805⟩,⟨⟨(R u7 Z688 7),Z3923,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u76 Z1417 76),Z2357,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z902,Z4041,Z902,Z902⟩,Z1528,(R Z2562 u58 58),Z3341⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3633,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1100 70),Z4160,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1857,Z2745⟩,⟨⟨Z466,Z3832,Z466,Z466⟩,(R u121 (R u91 Z1258 91) 121),(R Z2142 u58 58),Z2836⟩,⟨⟨Z775,Z3945,Z775,Z775⟩,(R Z1453 u61 61),Z2378,Z3187⟩,⟨⟨Z952,Z4060,Z952,Z952⟩,Z1563,Z2607,Z3413⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3725,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1142 71),(R u6 Z1914 6),Z2762⟩,⟨⟨Z607,Z3874,Z607,Z607⟩,(R Z1318 u122 122),Z2285,(R Z2885 u64 64)⟩,⟨⟨(R u65 Z824 65),Z3983,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1483,(R u111 Z2465 111),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z983,Z4094,Z983,Z983⟩,Z1625,Z2651,Z3495⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3762,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1176,Z1952,Z2785⟩,⟨⟨(R u6 Z647 6),Z3901,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1400 u12 12) u27 27),Z2334,Z2910⟩,⟨⟨Z870,Z4004,Z870,Z870⟩,Z1505,(R u57 Z2506 57),(R Z3313 u127 127)⟩,⟨⟨(R Z1025 u5 5),Z4114,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u99 (R u65 Z1670 65) 99),Z2667,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3610,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u6 Z1073 6),Z4145,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1742 u100 100),Z2706⟩,⟨⟨Z421,Z3806,Z421,Z421⟩,(R u57 Z1223 57),(R u57 Z2072 57),Z2809⟩,⟨⟨(R u111 (R u71 Z721 71) 111),Z3927,(R u111 (R u71 Z721 71) 111),(R u111 (R u71 Z721 71) 111)⟩,(R u76 Z1421 76),Z2362,(R u121 Z3138 121)⟩,⟨⟨Z925,Z4045,Z925,Z925⟩,Z1532,Z2568,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3661,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1110,Z1869,Z2750⟩,⟨⟨(R (R u76 (R Z575 u75 75) 76) u108 108),Z3839,(R (R u76 (R Z575 u75 75) 76) u108 108),(R (R u76 (R Z575 u75 75) 76) u108 108)⟩,Z1274,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z2857 u103 103) u127 127)⟩,⟨⟨(R u76 Z784 76),(R Z3955 u100 100),(R u76 Z784 76),(R u76 Z784 76)⟩,Z1462,(R u111 (R u107 Z2409 107) 111),Z3194⟩,⟨⟨Z962,Z4079,Z962,Z962⟩,(R u91 Z1572 91),(R (R Z2619 u35 35) u59 59),Z3441⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3733,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1150 71),(R u6 Z1923 6),Z2767⟩,⟨⟨Z618,Z3878,Z618,Z618⟩,(R u91 Z1349 91),(R (R Z2300 u47 47) u61 61),Z2890⟩,⟨⟨(R u65 Z834 65),Z3989,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1487,Z2475,Z3301⟩,⟨⟨Z992,Z4098,Z992,Z992⟩,Z1629,Z2655,Z3506⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3771,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1186,(R (R Z1979 u35 35) u47 47),Z2790⟩,⟨⟨(R u6 Z653 6),Z3907,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1405 91),Z2339,(R u57 Z2928 57)⟩,⟨⟨Z878,Z4008,Z878,Z878⟩,Z1512,(R u121 Z2522 121),Z3318⟩,⟨⟨Z1034,Z4118,Z1034,Z1034⟩,(R u99 (R u65 Z1682 65) 99),Z2678,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3615,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,Z4150,Z1079,Z1079⟩,(R (R (R u99 (R Z1795 u67 67) 99) u100 100) u103 103),Z2713⟩,⟨⟨(R Z443 u12 12),Z3817,(R Z443 u12 12),(R Z443 u12 12)⟩,(R u57 Z1235 57),(R Z2086 u43 43),(R u63 Z2815 63)⟩,⟨⟨Z739,Z3931,Z739,Z739⟩,Z1434,Z2367,(R Z3155 u127 127)⟩,⟨⟨Z931,(R Z4051 u100 100),Z931,Z931⟩,(R u63 Z1538 63),Z2583,Z3380⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3686,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1120 7),Z1884,Z2754⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z3860,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,(R Z1292 u58 58),(R u44 Z2235 44),Z2862⟩,⟨⟨(R u1 Z798 1),Z3965,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1475,(R (R u111 (R Z2432 u103 103) 111) u127 127),Z3204⟩,⟨⟨Z972,Z4084,Z972,Z972⟩,(R Z1610 u64 64),Z2627,Z3469⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3741,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u71 Z1156 71),(R u70 Z1938 70),Z2776⟩,⟨⟨(R Z628 u69 69),Z3882,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u91 (R Z1372 u75 75) 91) u123 123),(R u111 Z2306 111),Z2901⟩,⟨⟨Z847,Z3993,Z847,Z847⟩,Z1492,(R u57 Z2490 57),Z3305⟩,⟨⟨Z1002,(R Z4104 u100 100),Z1002,Z1002⟩,Z1637,Z2659,Z3512⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3776,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1193,Z2016,Z2794⟩,⟨⟨(R u70 Z668 70),Z3913,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 (R u76 Z1409 76) 91),Z2343,(R u121 Z2943 121)⟩,⟨⟨Z886,Z4012,Z886,Z886⟩,Z1517,(R u121 Z2529 121),Z3323⟩,⟨⟨Z1041,Z4132,Z1041,Z1041⟩,Z1699,Z2686,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1053 u69 69),Z4137,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1715,(R Z2697 u100 100)⟩,⟨⟨(R u1 Z377 1),Z3786,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1202,Z2028,Z2802⟩,⟨⟨(R u70 Z677 70),Z3918,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1414,Z2354,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z896,Z4037,Z896,Z896⟩,Z1523,Z2542,Z3333⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3625,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u70 Z1095 70),Z4156,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u44 Z1819 44),Z2728⟩,⟨⟨(R u76 Z459 76),Z3828,(R u76 Z459 76),(R u76 Z459 76)⟩,(R u121 Z1252 121),(R u44 Z2130 44),(R u63 Z2824 63)⟩,⟨⟨Z769,Z3936,Z769,Z769⟩,(R Z1450 u61 61),Z2374,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u91 Z942 91),Z4057,(R u91 Z942 91),(R u91 Z942 91)⟩,(R Z1555 u27 27),(R Z2592 u122 122),Z3388⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3703,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1129 7),Z1905,Z2759⟩,⟨⟨Z599,Z3866,Z599,Z599⟩,Z1303,(R u44 (R Z2249 u12 12) 44),Z2882⟩,⟨⟨(R u1 Z811 1),Z3975,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1480,(R (R Z2459 u47 47) u64 64),(R Z3210 u122 122)⟩,⟨⟨Z977,(R Z4090 u100 100),Z977,Z977⟩,Z1617,Z2648,Z3488⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3758,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1170,(R u70 Z1949 70),Z2782⟩,⟨⟨(R u6 Z641 6),Z3895,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1388,Z2331,Z2907⟩,⟨⟨Z863,Z4001,Z863,Z863⟩,Z1499,(R u57 Z2502 57),Z3310⟩,⟨⟨Z1017,(R Z4109 u100 100),Z1017,Z1017⟩,(R u1 Z1650 1),Z2664,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3596,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u6 Z1067 6),Z4142,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1727,Z2701⟩,⟨⟨(R u65 Z402 65),Z3801,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1212,(R (R Z2059 u100 100) u103 103),Z2806⟩,⟨⟨(R u7 Z694 7),Z3924,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u76 Z1418 76),Z2358,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z905,Z4042,Z905,Z905⟩,Z1529,(R Z2563 u58 58),Z3353⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3635,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1102 70),Z4162,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1860,Z2747⟩,⟨⟨Z472,Z3833,Z472,Z472⟩,(R u121 Z1260 121),Z2161,Z2839⟩,⟨⟨(R u76 Z777 76),Z3947,(R u76 Z777 76),(R u76 Z777 76)⟩,(R Z1454 u61 61),Z2379,Z3188⟩,⟨⟨Z953,Z4061,Z953,Z953⟩,(R u91 Z1565 91),(R (R Z2615 u35 35) u59 59),Z3415⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3729,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1144 71),(R u6 Z1915 6),Z2764⟩,⟨⟨Z609,Z3875,Z609,Z609⟩,(R Z1319 u122 122),Z2294,Z2886⟩,⟨⟨(R u65 Z826 65),Z3984,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1484,(R u111 Z2469 111),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z984,Z4095,Z984,Z984⟩,Z1626,Z2652,Z3500⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u103 103),Z3763,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u103 103)⟩,Z1178,(R u7 Z1962 7),Z2786⟩,⟨⟨(R u6 Z648 6),Z3902,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1402 91),Z2335,Z2911⟩,⟨⟨Z872,Z4005,Z872,Z872⟩,Z1509,Z2511,(R Z3314 u127 127)⟩,⟨⟨(R Z1027 u5 5),Z4115,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1673 65),Z2674,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3611,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u6 Z1074 6),Z4147,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1743 u100 100),Z2707⟩,⟨⟨Z427,Z3808,Z427,Z427⟩,(R u57 Z1225 57),(R u57 Z2074 57),(R u63 Z2811 63)⟩,⟨⟨(R u71 Z726 71),Z3928,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1428,Z2363,(R u121 Z3148 121)⟩,⟨⟨(R u91 Z926 91),Z4046,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1533,Z2570,Z3375⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3663,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u7 Z1113 7),(R Z1874 u5 5),Z2751⟩,⟨⟨(R (R u76 (R Z576 u75 75) 76) u108 108),Z3854,(R (R u76 (R Z576 u75 75) 76) u108 108),(R (R u76 (R Z576 u75 75) 76) u108 108)⟩,Z1277,(R (R Z2168 u105 105) u122 122),(R (R Z2858 u103 103) u127 127)⟩,⟨⟨Z789,Z3957,Z789,Z789⟩,Z1466,(R u111 Z2412 111),Z3198⟩,⟨⟨Z963,Z4081,Z963,Z963⟩,(R Z1584 u127 127),(R (R Z2620 u35 35) u59 59),Z3443⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3735,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1152 71),(R u6 Z1924 6),Z2768⟩,⟨⟨Z622,Z3879,Z622,Z622⟩,(R u91 Z1353 91),(R (R Z2302 u47 47) u61 61),Z2892⟩,⟨⟨(R u65 Z835 65),Z3990,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1488,Z2476,Z3302⟩,⟨⟨Z993,Z4099,Z993,Z993⟩,Z1634,Z2656,Z3508⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3773,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1187,Z2011,Z2791⟩,⟨⟨(R u70 Z661 70),Z3908,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1406 91),Z2340,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z880,Z4009,Z880,Z880⟩,Z1513,(R u121 Z2523 121),Z3319⟩,⟨⟨Z1035,Z4119,Z1035,Z1035⟩,(R u65 Z1685 65),Z2680,Z3564⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3616,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u70 Z1086 70),Z4151,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u44 Z1810 44),(R Z2721 u61 61)⟩,⟨⟨(R u76 Z450 76),Z3823,(R u76 Z450 76),(R u76 Z450 76)⟩,(R Z1237 u27 27),Z2117,(R u63 Z2817 63)⟩,⟨⟨Z749,Z3932,Z749,Z749⟩,Z1436,Z2368,Z3158⟩,⟨⟨(R u91 Z933 91),Z4052,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u63 Z1543 63),Z2586,Z3382⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3689,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1122 7),Z1886,Z2755⟩,⟨⟨Z580,Z3861,Z580,Z580⟩,(R Z1293 u58 58),(R u44 Z2237 44),Z2863⟩,⟨⟨(R u1 Z802 1),Z3967,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1476,Z2435,(R Z3205 u122 122)⟩,⟨⟨Z973,Z4085,Z973,Z973⟩,(R Z1611 u64 64),(R u99 Z2630 99),Z3470⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3742,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1158,(R u70 Z1940 70),Z2777⟩,⟨⟨(R Z631 u69 69),Z3883,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R u91 (R Z1373 u75 75) 91) u123 123),(R u111 Z2317 111),Z2902⟩,⟨⟨Z854,Z3994,Z854,Z854⟩,Z1493,(R u57 Z2493 57),Z3306⟩,⟨⟨Z1003,(R Z4105 u100 100),Z1003,Z1003⟩,Z1638,Z2660,Z3515⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3778,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1194,Z2017,Z2796⟩,⟨⟨(R u70 Z670 70),Z3914,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1410 91),Z2345,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123)⟩,⟨⟨Z889,Z4032,Z889,Z889⟩,Z1518,(R u121 Z2531 121),Z3325⟩,⟨⟨Z1043,Z4133,Z1043,Z1043⟩,Z1701,Z2688,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3593,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1056 u69 69),Z4138,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1716,(R Z2698 u100 100)⟩,⟨⟨(R u1 Z385 1),Z3787,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1204,Z2033,Z2803⟩,⟨⟨(R u70 Z679 70),Z3921,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u76 Z1415 76),Z2355,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z897,Z4039,Z897,Z897⟩,Z1525,Z2548,Z3335⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3629,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u70 Z1097 70),Z4158,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1822 u35 35),Z2730⟩,⟨⟨(R u76 Z460 76),Z3829,(R u76 Z460 76),(R u76 Z460 76)⟩,(R u121 (R u91 Z1255 91) 121),(R u44 Z2132 44),Z2829⟩,⟨⟨(R u76 Z771 76),Z3939,(R u76 Z771 76),(R u76 Z771 76)⟩,(R Z1451 u61 61),Z2376,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z947 u67 67),Z4058,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u91 Z1561 91),(R Z2593 u122 122),Z3390⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3708,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1130 7),(R u6 Z1909 6),Z2760⟩,⟨⟨(R Z601 u5 5),Z3868,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1312,Z2276,(R Z2883 u64 64)⟩,⟨⟨Z814,Z3981,Z814,Z814⟩,Z1481,(R u111 Z2463 111),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z981,Z4091,Z981,Z981⟩,Z1623,Z2649,Z3489⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3759,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1172,(R u70 Z1950 70),Z2783⟩,⟨⟨(R u6 Z642 6),Z3897,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1390,Z2332,Z2908⟩,⟨⟨Z866,Z4002,Z866,Z866⟩,Z1500,(R u57 Z2503 57),(R Z3311 u127 127)⟩,⟨⟨Z1019,(R Z4110 u100 100),Z1019,Z1019⟩,(R u1 Z1659 1),Z2665,Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3602,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u6 Z1069 6),Z4143,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1736,Z2703⟩,⟨⟨(R u65 Z411 65),Z3803,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1214,(R (R Z2060 u100 100) u103 103),Z2807⟩,⟨⟨(R u7 Z700 7),Z3925,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1419,Z2360,(R u121 Z3136 121)⟩,⟨⟨(R Z919 u27 27),Z4043,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1530,(R Z2565 u58 58),Z3357⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3641,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1103 70),Z4163,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1863,Z2748⟩,⟨⟨(R u76 Z565 76),Z3835,(R u76 Z565 76),(R u76 Z565 76)⟩,(R u121 Z1261 121),(R (R (R Z2164 u105 105) u108 108) u122 122),Z2845⟩,⟨⟨(R u76 Z778 76),Z3951,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1459,Z2380,Z3192⟩,⟨⟨Z956,Z4077,Z956,Z956⟩,(R u91 Z1566 91),(R Z2616 u59 59),Z3417⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3730,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1146 71),(R u6 Z1920 6),Z2765⟩,⟨⟨Z612,Z3876,Z612,Z612⟩,(R Z1320 u122 122),(R (R Z2297 u47 47) u61 61),Z2888⟩,⟨⟨(R u65 Z830 65),Z3987,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1485,(R u111 Z2470 111),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z986,Z4096,Z986,Z986⟩,Z1627,Z2653,Z3501⟩⟩,⟨⟨⟨Z315,Z3765,Z315,Z315⟩,Z1181,(R u7 Z1968 7),Z2787⟩,⟨⟨(R u6 Z650 6),Z3905,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1403 91),Z2336,(R u57 Z2926 57)⟩,⟨⟨Z873,Z4006,Z873,Z873⟩,Z1510,(R u121 Z2516 121),(R Z3315 u127 127)⟩,⟨⟨Z1031,Z4116,Z1031,Z1031⟩,(R u65 Z1676 65),Z2675,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1076 6),Z4148,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1744,Z2710⟩,⟨⟨Z431,Z3811,Z431,Z431⟩,(R u57 Z1226 57),(R u57 Z2081 57),Z2812⟩,⟨⟨(R u111 (R u71 Z727 71) 111),Z3929,(R u111 (R u71 Z727 71) 111),(R u111 (R u71 Z727 71) 111)⟩,Z1430,Z2365,(R u121 Z3149 121)⟩,⟨⟨Z928,Z4049,Z928,Z928⟩,Z1534,Z2573,Z3376⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3670,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,(R u7 Z1116 7),(R Z1875 u5 5),Z2752⟩,⟨⟨(R (R u76 (R Z577 u75 75) 76) u108 108),Z3858,(R (R u76 (R Z577 u75 75) 76) u108 108),(R (R u76 (R Z577 u75 75) 76) u108 108)⟩,Z1283,(R (R Z2169 u108 108) u122 122),Z2859⟩,⟨⟨Z792,Z3961,Z792,Z792⟩,Z1468,(R u111 (R u107 Z2415 107) 111),Z3199⟩,⟨⟨Z964,Z4082,Z964,Z964⟩,Z1587,(R u99 Z2623 99),Z3445⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3737,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1153 71),(R u6 Z1925 6),Z2770⟩,⟨⟨Z625,Z3880,Z625,Z625⟩,(R (R u91 Z1370 91) u123 123),(R u111 Z2304 111),Z2895⟩,⟨⟨Z840,(R Z3991 u100 100),Z840,Z840⟩,Z1490,(R Z2487 u108 108),Z3303⟩,⟨⟨Z998,Z4100,Z998,Z998⟩,Z1635,Z2657,Z3509⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3774,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1189,Z2013,Z2792⟩,⟨⟨(R u70 Z664 70),Z3911,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 (R u76 Z1407 76) 91),Z2341,(R u121 Z2939 121)⟩,⟨⟨Z882,Z4010,Z882,Z882⟩,Z1514,(R u121 Z2525 121),Z3320⟩,⟨⟨Z1037,Z4120,Z1037,Z1037⟩,Z1693,Z2682,Z3566⟩⟩⟩,⟨⟨⟨⟨Z35,Z3617,Z35,Z35⟩,⟨(R u70 Z1089 70),Z4153,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1812,(R Z2722 u61 61)⟩,⟨⟨(R u76 Z451 76),Z3824,(R u76 Z451 76),(R u76 Z451 76)⟩,(R u121 (R u91 Z1246 91) 121),(R u44 Z2121 44),(R u63 Z2820 63)⟩,⟨⟨Z755,Z3933,Z755,Z755⟩,Z1440,Z2369,Z3178⟩,⟨⟨(R u91 Z935 91),Z4054,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u63 Z1544 63),(R Z2588 u122 122),Z3384⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3690,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1124 7),Z1895,Z2756⟩,⟨⟨Z587,Z3862,Z587,Z587⟩,(R Z1294 u58 58),(R u44 Z2240 44),Z2865⟩,⟨⟨(R u1 Z804 1),Z3969,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1477,(R u44 Z2446 44),(R Z3206 u122 122)⟩,⟨⟨Z974,Z4086,Z974,Z974⟩,(R Z1612 u64 64),(R u99 Z2636 99),Z3472⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3746,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1163,(R u70 Z1941 70),Z2778⟩,⟨⟨Z633,Z3884,Z633,Z633⟩,(R (R u91 (R Z1374 u75 75) 91) u123 123),(R Z2327 u105 105),Z2903⟩,⟨⟨Z856,Z3997,Z856,Z856⟩,Z1494,(R u57 Z2496 57),Z3307⟩,⟨⟨Z1004,(R Z4106 u100 100),Z1004,Z1004⟩,Z1639,Z2661,Z3517⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3780,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1196,Z2019,Z2797⟩,⟨⟨(R u70 Z673 70),(R Z3915 u100 100),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 (R u76 Z1411 76) 91),Z2346,Z3052⟩,⟨⟨Z892,Z4034,Z892,Z892⟩,Z1519,(R u121 Z2532 121),Z3327⟩,⟨⟨Z1045,Z4134,Z1045,Z1045⟩,Z1705,Z2691,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3594,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1057,Z4140,Z1057,Z1057⟩,Z1724,(R Z2699 u100 100)⟩,⟨⟨(R u1 Z386 1),Z3789,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1207,Z2034,Z2804⟩,⟨⟨Z686,Z3922,Z686,Z686⟩,Z1416,Z2356,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z898,Z4040,Z898,Z898⟩,Z1526,Z2551,Z3339⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3632,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1099 70),Z4159,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1852,Z2736⟩,⟨⟨(R u76 Z463 76),Z3830,(R u76 Z463 76),(R u76 Z463 76)⟩,(R u121 (R u91 Z1257 91) 121),Z2135,Z2833⟩,⟨⟨(R u76 Z772 76),Z3940,(R u76 Z772 76),(R u76 Z772 76)⟩,(R Z1452 u61 61),Z2377,Z3186⟩,⟨⟨Z951,Z4059,Z951,Z951⟩,Z1562,Z2594,Z3412⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3710,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1139 71),(R u6 Z1912 6),Z2761⟩,⟨⟨(R Z602 u5 5),Z3873,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1317 u122 122),Z2283,(R Z2884 u64 64)⟩,⟨⟨(R u65 Z821 65),Z3982,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1482,(R u111 Z2464 111),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z982,Z4093,Z982,Z982⟩,Z1624,Z2650,Z3491⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3761,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1174,(R u70 Z1951 70),Z2784⟩,⟨⟨(R u6 Z644 6),Z3899,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1393,Z2333,Z2909⟩,⟨⟨Z868,Z4003,Z868,Z868⟩,Z1502,(R u57 Z2505 57),(R Z3312 u127 127)⟩,⟨⟨Z1022,(R Z4111 u100 100),Z1022,Z1022⟩,(R Z1661 u35 35),Z2666,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3603,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u6 Z1071 6),Z4144,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1741 u100 100),Z2704⟩,⟨⟨(R (R Z417 u75 75) u105 105),Z3805,(R (R Z417 u75 75) u105 105),(R (R Z417 u75 75) u105 105)⟩,Z1216,(R u57 Z2070 57),(R u63 Z2808 63)⟩,⟨⟨(R u71 Z720 71),Z3926,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u76 Z1420 76),Z2361,(R u121 Z3137 121)⟩,⟨⟨(R Z924 u27 27),Z4044,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1531,(R Z2567 u58 58),Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3656,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,Z4165,Z1105,Z1105⟩,Z1866,Z2749⟩,⟨⟨(R u76 (R Z574 u75 75) 76),Z3837,(R u76 (R Z574 u75 75) 76),(R u76 (R Z574 u75 75) 76)⟩,Z1269,(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z2856 u103 103) u127 127)⟩,⟨⟨Z781,Z3953,Z781,Z781⟩,Z1460,Z2381,Z3193⟩,⟨⟨Z960,(R Z4078 u100 100),Z960,Z960⟩,(R u91 Z1571 91),(R (R Z2618 u35 35) u59 59),Z3418⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3732,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1148 71),(R u6 Z1921 6),Z2766⟩,⟨⟨Z616,Z3877,Z616,Z616⟩,(R Z1321 u122 122),(R (R Z2299 u47 47) u61 61),Z2889⟩,⟨⟨(R u65 Z832 65),Z3988,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1486,(R u111 Z2471 111),(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63)⟩,⟨⟨Z987,Z4097,Z987,Z987⟩,Z1628,Z2654,Z3505⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3769,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1184,(R u7 Z1974 7),Z2788⟩,⟨⟨(R u6 Z651 6),Z3906,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 (R u76 Z1404 76) 91),Z2337,(R u57 Z2927 57)⟩,⟨⟨Z875,Z4007,Z875,Z875⟩,Z1511,(R u121 Z2519 121),Z3317⟩,⟨⟨Z1032,Z4117,Z1032,Z1032⟩,(R u99 (R u65 Z1679 65) 99),Z2677,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1077 6),Z4149,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u107 (R u99 Z1786 99) 107),Z2712⟩,⟨⟨Z440,Z3816,Z440,Z440⟩,(R u57 Z1234 57),(R u57 Z2083 57),(R u63 Z2814 63)⟩,⟨⟨(R u111 (R u71 Z732 71) 111),Z3930,(R u111 (R u71 Z732 71) 111),(R u111 (R u71 Z732 71) 111)⟩,Z1431,Z2366,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z929 91),Z4050,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1537,Z2579,Z3378⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3682,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1118 7),Z1883,Z2753⟩,⟨⟨(R (R u76 (R Z578 u75 75) 76) u108 108),Z3859,(R (R u76 (R Z578 u75 75) 76) u108 108),(R (R u76 (R Z578 u75 75) 76) u108 108)⟩,(R Z1291 u58 58),(R u44 Z2234 44),Z2860⟩,⟨⟨(R u1 Z795 1),Z3963,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1469,(R u111 (R u107 Z2421 107) 111),Z3200⟩,⟨⟨Z966,Z4083,Z966,Z966⟩,(R Z1609 u64 64),(R u99 Z2626 99),Z3446⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3739,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u71 Z1155 71),(R u70 Z1935 70),Z2771⟩,⟨⟨(R Z627 u69 69),Z3881,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u91 (R Z1371 u75 75) 91) u123 123),(R u111 Z2305 111),Z2896⟩,⟨⟨Z845,(R Z3992 u100 100),Z845,Z845⟩,Z1491,Z2488,Z3304⟩,⟨⟨Z999,(R Z4102 u100 100),Z999,Z999⟩,Z1636,Z2658,Z3510⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3775,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1191,Z2014,Z2793⟩,⟨⟨(R u70 Z667 70),Z3912,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1408 91),Z2342,(R u121 Z2941 121)⟩,⟨⟨Z884,Z4011,Z884,Z884⟩,Z1516,(R u121 Z2528 121),Z3321⟩,⟨⟨Z1039,Z4121,Z1039,Z1039⟩,Z1696,Z2684,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3619,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u70 Z1091 70),Z4154,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u44 Z1814 44),(R Z2724 u61 61)⟩,⟨⟨Z454,Z3826,Z454,Z454⟩,(R u121 Z1249 121),Z2124,(R u63 Z2821 63)⟩,⟨⟨(R Z760 u12 12),Z3934,(R Z760 u12 12),(R Z760 u12 12)⟩,Z1442,Z2371,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z937,Z4055,Z937,Z937⟩,(R u63 Z1549 63),(R Z2589 u122 122),Z3385⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3696,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1126 7),(R (R Z1900 u69 69) u103 103),Z2757⟩,⟨⟨Z590,Z3863,Z590,Z590⟩,(R Z1295 u58 58),(R u44 (R (R Z2245 u12 12) u43 43) 44),(R Z2880 u64 64)⟩,⟨⟨(R u1 Z806 1),Z3971,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1478,(R u44 Z2448 44),(R Z3207 u122 122)⟩,⟨⟨Z975,Z4087,Z975,Z975⟩,(R Z1613 u64 64),(R Z2642 u123 123),Z3473⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3749,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1164,(R u70 Z1944 70),Z2780⟩,⟨⟨(R u6 Z635 6),Z3885,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1375,Z2329,Z2904⟩,⟨⟨Z858,Z3999,Z858,Z858⟩,Z1496,(R u57 Z2497 57),Z3308⟩,⟨⟨Z1009,(R Z4107 u100 100),Z1009,Z1009⟩,Z1640,Z2662,Z3519⟩⟩,⟨⟨⟨Z368,Z3783,Z368,Z368⟩,Z1198,Z2023,Z2800⟩,⟨⟨(R u70 Z674 70),(R Z3916 u100 100),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1412,Z2348,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z894,Z4035,Z894,Z894⟩,Z1520,Z2537,Z3328⟩,⟨⟨Z1048,Z4135,Z1048,Z1048⟩,Z1707,(R Z2694 u100 100),Z3585⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2456280 ok2456280)
