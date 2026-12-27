import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2458783 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1153052362329948336) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 17046757502) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 141300197728441) (lf 414381199000682522)) (node (node (lf 9961593105864873607174) (lf 17249050873) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686309) (lf 109963377180726) (lf 11879686309) (lf 11879686309)) (lf 127007083520195) (lf 69825364451359)) (node (node (lf 100615985488019) (lf 3178809) (lf 100615985488019) (lf 100615985488019)) (node (lf 101167217803412) (lf 128657491050586) (lf 101167217803412) (lf 101167217803412)) (lf 6241755205) (lf 59930162520133)) (node (node (lf 4228128799) (lf 12080685108) (lf 4228128799) (lf 4228128799)) (lf 11658617006051033448476) (lf 46734814781461) (lf 59930565189677))) (node (node (node (lf 873787397950718084) (lf 1153058409375531192) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875298467) (lf 14362484822) (lf 127005875298467) (lf 127005875298467)) (lf 5033746499) (lf 53332555767885)) (node (node (lf 1187977) (lf 3260675) (lf 1187977) (lf 1187977)) (node (lf 7449600047) (lf 123157785346106) (lf 7449600047) (lf 7449600047)) (lf 44535120453641) (lf 140202699579599)) (node (node (lf 828750302433935496) (lf 3342661) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015642742935) (lf 136354877866086) (lf 105015642742935) (lf 105015642742935)) (lf 5436465227) (lf 1062977070777794724)) (node (node (lf 14966579351) (lf 15033475168) (lf 14966579351) (lf 14966579351)) (lf 139100905971885) (lf 990910679573102740) (lf 16980484269))) (node (node (node (lf 1237127) (lf 8389361724) (lf 1237127) (lf 1237127)) (node (lf 58827026571307) (lf 17046839422) (lf 58827026571307) (lf 58827026571307)) (lf 55530505183301) (lf 121510733455565)) (node (node (lf 10403111059) (lf 3326223) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 16913006716) (lf 11879702701) (lf 11879702701)) (lf 128107132035209) (lf 123710025212113)) (node (node (lf 120407060603027) (lf 3195229) (lf 120407060603027) (lf 120407060603027)) (lf 12953526455) (lf 16040714443) (lf 127558852591782)) (node (node (lf 1335331) (lf 1187975) (lf 1335331) (lf 1335331)) (lf 11732412989545260630046) (lf 118761685827734) (lf 16040943823))) (node (node (node (lf 1679505) (lf 69826371108926) (lf 1679505) (lf 1679505)) (node (lf 1053937981860438178) (lf 100067638165556) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7822338331541218279556) (lf 9298154428528259072156)) (node (node (lf 14295474325) (lf 3178789) (lf 14295474325) (lf 14295474325)) (node (lf 31339638579221) (lf 126458065109076) (lf 31339638579221) (lf 31339638579221)) (lf 129206375243971) (lf 8302034753247350751392)) (node (node (lf 6241624093) (lf 3309935) (lf 6241624093) (lf 6241624093)) (lf 34638576050203) (lf 15101206733) (lf 61030211084331)) (node (node (lf 29139809902627) (lf 14362402902) (lf 29139809902627) (lf 29139809902627)) (lf 9371810785588751548574) (lf 136903762026697) (lf 16040927441)))) (node (node (node (node (lf 548883) (lf 811059) (lf 548883) (lf 548883)) (node (lf 30239321546787) (lf 12080783412) (lf 30239321546787) (lf 30239321546787)) (lf 141300197695665) (lf 14967070875)) (node (node (lf 1302663) (lf 17249050817) (lf 1302663) (lf 1302663)) (node (lf 15906218149) (lf 123157516910646) (lf 15906218149) (lf 15906218149)) (lf 118211393151171) (lf 123710025195735)) (node (node (lf 7896026205551422750854) (lf 3178813) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638441930775) (lf 125359358771296) (lf 34638441930775) (lf 34638441930775)) (lf 14027432139) (lf 59380406698052)) (node (node (lf 6375596059) (lf 12483338298) (lf 6375596059) (lf 6375596059)) (lf 106115557187741) (lf 46734747664404) (lf 68726792429613))) (node (node (node (lf 303109) (lf 2072763) (lf 303109) (lf 303109)) (node (lf 1035927981061849222) (lf 15033573472) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 6644392003) (lf 68725987057693)) (node (node (lf 1204243) (lf 3227913) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 136351925076026) (lf 12819243183) (lf 12819243183)) (lf 40136872591368) (lf 9371954918371161194654)) (node (node (lf 972878685320429704) (lf 3162443) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 855785096552431766) (lf 138554169589866) (lf 855785096552431766) (lf 855785096552431766)) (lf 5302214727) (lf 61029808136231)) (node (node (lf 1297054836638056464) (lf 15436128358) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 9298023808194401697948) (lf 47834326425623) (lf 1957999))) (node (node (node (lf 9740061023700435124228) (lf 17249050845) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 58827831861283) (lf 1572904) (lf 58827831861283) (lf 58827831861283)) (lf 97926681079912863791333380) (lf 139103053766813)) (node (node (lf 46732801122323) (lf 3277077) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691421747) (lf 119860189937736) (lf 3691421747) (lf 3691421747)) (lf 8560262142083443769480) (lf 123710025179297)) (node (node (lf 981871590655615122) (lf 3277151) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184565) (lf 8781650092566125297862) (lf 128108608659657)) (node (node (lf 6644080675) (lf 12080701492) (lf 6644080675) (lf 6644080675)) (lf 140200686117051) (lf 119311441764553) (lf 16040911023))) (node (node (node (lf 1417373) (lf 17114718431) (lf 1417373) (lf 1417373)) (node (lf 1417261) (lf 116560312827956) (lf 1417261) (lf 1417261)) (lf 8412670172896167501956) (lf 53332690034767)) (node (node (lf 1237015) (lf 3162407) (lf 1237015) (lf 1237015)) (node (lf 33538661720085) (lf 139652204838996) (lf 33538661720085) (lf 33538661720085)) (lf 981897982156300482) (lf 9445746396616225063072)) (node (node (lf 12684861595) (lf 3219847) (lf 12684861595) (lf 12684861595)) (lf 270248416591036442) (lf 6107603027) (lf 61030076801099)) (node (node (lf 55528357437477) (lf 15033491552) (lf 55528357437477) (lf 55528357437477)) (lf 106115691421881) (lf 15101272265) (lf 17248919785)))) (node (node (node (node (lf 1335429) (lf 141303956185305) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 12483436602) (lf 56628540153895) (lf 56628540153895)) (lf 9445602264933595480224) (lf 53332555817037)) (node (node (lf 1695903) (lf 141303956119745) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 136351656640566) (lf 3288719399) (lf 3288719399)) (lf 7896134315035445444742) (lf 123710025162959)) (node (node (lf 14563860629) (lf 3162431) (lf 14563860629) (lf 14563860629)) (node (lf 34638307581975) (lf 138553498501216) (lf 34638307581975) (lf 34638307581975)) (lf 14027432133) (lf 130307766132933)) (node (node (lf 10805829787) (lf 13422862408) (lf 10805829787) (lf 10805829787)) (lf 139100906021045) (lf 121510599237781) (lf 16980484331))) (node (node (node (lf 1351813) (lf 1925339) (lf 1351813) (lf 1351813)) (node (lf 31338833174537) (lf 15436226662) (lf 31338833174537) (lf 31338833174537)) (lf 13624729795) (lf 105181121531399715726983196)) (node (node (lf 5570207763) (lf 3260685) (lf 5570207763) (lf 5570207763)) (node (lf 16040452267) (lf 14228652116) (lf 16040452267) (lf 16040452267)) (lf 128106595147973) (lf 1843297)) (node (node (lf 50031738740763) (lf 3293515) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524279136309) (lf 139654889193596) (lf 66524279136309) (lf 66524279136309)) (lf 7449731143) (lf 60480052314150)) (node (node (lf 12953329823) (lf 16644087928) (lf 12953329823) (lf 12953329823)) (lf 1564735) (lf 47834259308566) (lf 69826438324303))) (node (node (node (lf 368657) (lf 139104127525053) (lf 368657) (lf 368657)) (node (lf 96218878664867) (lf 14630469672) (lf 96218878664867) (lf 96218878664867)) (lf 125907571876035) (lf 139103322218701)) (node (node (lf 10182981059645553156100) (lf 3277079) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3959873587) (lf 128656283091016) (lf 3959873587) (lf 3959873587)) (lf 58829979639883) (lf 123709890961617)) (node (node (lf 2214830107) (lf 3309923) (lf 2214830107) (lf 2214830107)) (lf 1531963) (lf 12396576851988690042896) (lf 16712016101)) (node (node (lf 6644129827) (lf 12483354682) (lf 6644129827) (lf 6644129827)) (lf 140200686117039) (lf 136904298930391) (lf 131407411994799))) (node (node (node (lf 253969) (lf 1153061708313116862) (lf 253969) (lf 253969)) (node (lf 3288703013) (lf 125356405981236) (lf 3288703013) (lf 3288703013)) (lf 47834058006599) (lf 69825498701911)) (node (node (lf 10256632915856606773254) (lf 3162411) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 270245118056103956) (lf 126458199326806) (lf 270245118056103956) (lf 270245118056103956)) (lf 1679437) (lf 6778806307)) (node (node (lf 14832378013) (lf 1106053) (lf 14832378013) (lf 14832378013)) (lf 1548349) (lf 5839151171) (lf 495455339820105770)) (node (node (lf 88255274378863047984037892) (lf 15436144742) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691389105) (lf 1794139) (lf 17248919729)))) (node (node (node (node (lf 1597575) (lf 140754200363192) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 13422960712) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 4765294659) (lf 68725718605909)) (node (node (lf 139273) (lf 3187075) (lf 139273) (lf 139273)) (node (lf 4228243499) (lf 109963645616186) (lf 4228243499) (lf 4228243499)) (lf 8486466157489704943750) (lf 140202833862815)) (node (node (lf 10805747849) (lf 3350935) (lf 10805747849) (lf 10805747849)) (node (lf 279253966913847318) (lf 136354743648356) (lf 279253966913847318) (lf 279253966913847318)) (lf 15906480325) (lf 129757943210180)) (node (node (lf 10671579287) (lf 14362386518) (lf 10671579287) (lf 10671579287)) (lf 106115557138589) (lf 990910679573102740) (lf 16980484325))) (node (node (node (lf 188423) (lf 2072701) (lf 188423) (lf 188423)) (node (lf 252224121671548936) (lf 16644186232) (lf 252224121671548936) (lf 252224121671548936)) (lf 55530236715075) (lf 123709890978005)) (node (node (lf 3422773267) (lf 3211535) (lf 3422773267) (lf 3422773267)) (node (lf 8781505959783715651750) (lf 15302393956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107132035269) (lf 436900847076114464)) (node (node (lf 87421711769747) (lf 3342673) (lf 87421711769747) (lf 87421711769747)) (lf 1405189058262908968) (lf 14966989007) (lf 131407143297191)) (node (node (lf 15100813469) (lf 17046741118) (lf 15100813469) (lf 15100813469)) (lf 69823216705583) (lf 122610110881943) (lf 13503516619794991923246))) (node (node (node (lf 630829) (lf 8523726942) (lf 630829) (lf 630829)) (node (lf 129205167038635) (lf 15704342568) (lf 129205167038635) (lf 129205167038635)) (lf 117111747322053) (lf 9298167940976811344076)) (node (node (lf 99516339626131) (lf 3277083) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959840787) (lf 117661971955796) (lf 3959840787) (lf 3959840787)) (lf 12175328519692063703115) (lf 123709890896033)) (node (node (lf 2214830101) (lf 3162479) (lf 2214830101) (lf 2214830101)) (lf 33539064487979) (lf 14027448521) (lf 1117020816129425608)) (node (node (lf 11476983971) (lf 13422878792) (lf 11476983971) (lf 11476983971)) (lf 140200551833775) (lf 16711885015) (lf 17248936173))) (node (node (node (lf 647175) (lf 141304358969537) (lf 647175) (lf 647175)) (node (lf 7315365933) (lf 138550545711156) (lf 7315365933) (lf 7315365933)) (lf 56630687948871) (lf 52232909938767)) (node (node (lf 14429642899) (lf 3178801) (lf 14429642899) (lf 14429642899)) (node (lf 103915996881045) (lf 139652339056726) (lf 103915996881045) (lf 103915996881045)) (lf 7315497035) (lf 7181459523)) (node (node (lf 8117414157133615939732) (lf 1187973) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860077) (lf 102157552558725185994768402) (lf 1071986469458493610)) (node (node (lf 125905692565667) (lf 16644104312) (lf 125905692565667) (lf 125905692565667)) (lf 141300197744817) (lf 51133398278171) (lf 15638077617))))) (node (node (node (node (node (lf 286727) (lf 1153052362061512880) (lf 286727) (lf 286727)) (node (lf 1026919682161262724) (lf 327697) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 106115557105825) (lf 423388398255423514)) (node (node (lf 1302673) (lf 141304224751841) (lf 1302673) (lf 1302673)) (node (lf 12685025453) (lf 116560447045686) (lf 12685025453) (lf 12685025453)) (lf 118211393167559) (lf 69825364418639)) (node (node (lf 118208171532435) (lf 3211577) (lf 118208171532435) (lf 118208171532435)) (node (lf 103366241058964) (lf 136354072559706) (lf 103366241058964) (lf 103366241058964)) (lf 7315497029) (lf 59930162520101)) (node (node (lf 6375612447) (lf 12214255621) (lf 6375612447) (lf 6375612447)) (lf 11658900734477227884572) (lf 51132995510293) (lf 68726792478797))) (node (node (node (lf 1089541) (lf 2089213) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 14630469649) (lf 127005875364007) (lf 127005875364007)) (lf 5570617411) (lf 68725987057749)) (node (node (lf 1319057) (lf 3326211) (lf 1319057) (lf 1319057)) (node (lf 4058562945784431853606) (lf 125356808634426) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 43985364631620) (lf 140202699579551)) (node (node (lf 972865490509791368) (lf 3162439) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 104465954168998) (lf 138553901154406) (lf 104465954168998) (lf 104465954168998)) (lf 5436465223) (lf 1892455)) (node (node (lf 14966841503) (lf 15301640197) (lf 14966841503) (lf 14966841503)) (lf 139100905971869) (lf 1761367) (lf 139104127590605))) (node (node (node (lf 1368199) (lf 68726725247036) (lf 1368199) (lf 1368199)) (node (lf 32438613270563) (lf 12080021544) (lf 32438613270563) (lf 32438613270563)) (lf 55531042054213) (lf 139103053766869)) (node (node (lf 84672462880915) (lf 3178773) (lf 84672462880915) (lf 84672462880915)) (node (lf 12953460911) (lf 17047224446) (lf 12953460911) (lf 12953460911)) (lf 8560262142083443769540) (lf 141302345490653)) (node (node (lf 102815008776339) (lf 3244381) (lf 102815008776339) (lf 102815008776339)) (lf 136902151184567) (lf 14966972615) (lf 130857387475110)) (node (node (lf 2617548835) (lf 327687) (lf 2617548835) (lf 2617548835)) (lf 106115691405495) (lf 999917878962077846) (lf 16040943791))) (node (node (node (lf 1286277) (lf 17249067247) (lf 1286277) (lf 1286277)) (node (lf 1053944579064430763) (lf 102266661453876) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8412634141899923931268) (lf 9298167940976408625308)) (node (node (lf 14295670933) (lf 3195173) (lf 14295670933) (lf 14295670933)) (node (lf 33538661834789) (lf 128657088397396) (lf 33538661834789) (lf 33538661834789)) (lf 129207314784459) (lf 9445746397716005191840)) (node (node (lf 3394471143134332141588) (lf 3342703) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 279256166205636650) (lf 15101206729) (lf 59930565173323)) (node (node (lf 55528088969251) (lf 14630469639) (lf 55528088969251) (lf 55528088969251)) (lf 9371810785588751483038) (lf 14564368585) (lf 16040927409)))) (node (node (node (node (lf 548899) (lf 679987) (lf 548899) (lf 548899)) (node (lf 56627600613411) (lf 12214255633) (lf 56627600613411) (lf 56627600613411)) (lf 7121298999747529801888) (lf 999920078253801626)) (node (node (lf 1433735) (lf 141304224555201) (lf 1433735) (lf 1433735)) (node (lf 15906349229) (lf 125356540198966) (lf 15906349229) (lf 15906349229)) (lf 127007486173379) (lf 123710025195727)) (node (node (lf 10805764245) (lf 3195197) (lf 10805764245) (lf 10805764245)) (node (lf 34638307680295) (lf 126458870415456) (lf 34638307680295) (lf 34638307680295)) (lf 13758980293) (lf 59380406698020)) (node (node (lf 4228112407) (lf 1572869) (lf 4228112407) (lf 4228112407)) (lf 139101174472891) (lf 414377900465750036) (lf 13429720636300764741676))) (node (node (node (lf 565253) (lf 2089195) (lf 565253) (lf 565253)) (node (lf 1035927981531652230) (lf 15301640209) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 3615931174303144902723) (lf 68725718556749)) (node (node (lf 1543675923) (lf 3178765) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 138550948364346) (lf 16040468655) (lf 16040468655)) (lf 43985364631560) (lf 9371954918371161129118)) (node (node (lf 972878685320413320) (lf 3195211) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 104465886920854) (lf 139653681234026) (lf 104465886920854) (lf 104465886920854)) (lf 6375989323) (lf 60480052543558)) (node (node (lf 10805829789) (lf 15704342533) (lf 10805829789) (lf 10805829789)) (lf 9298023808194401632412) (lf 52232641372183) (lf 69826438324327))) (node (node (node (lf 9740205138888510980100) (lf 16980484317) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10994520702001000833058) (lf 13422362664) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97926681115943859833552900) (lf 123709890928845)) (node (node (lf 46732801187861) (lf 3162391) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 123158724870216) (lf 3959857203) (lf 3959857203)) (lf 8560262142083443753096) (lf 141302345490641)) (node (node (lf 981886983952629915) (lf 3318163) (lf 981886983952629915) (lf 981886983952629915)) (lf 16711622837) (lf 1712209) (lf 16712016103)) (node (node (lf 2886000675) (lf 12214255623) (lf 2886000675) (lf 2886000675)) (lf 106115691372719) (lf 136903762043093) (lf 17114718415))) (node (node (node (lf 1679517) (lf 17114718399) (lf 1679517) (lf 1679517)) (node (lf 3020251173) (lf 117659824472116) (lf 3020251173) (lf 3020251173)) (lf 1630279) (lf 69825498701915)) (node (node (lf 30238650327059) (lf 3211559) (lf 30238650327059) (lf 30238650327059)) (node (lf 270246767524986916) (lf 119861129461846) (lf 270246767524986916) (lf 270246767524986916)) (lf 1053955576194228418) (lf 6913040483)) (node (node (lf 14832345243) (lf 57349) (lf 14832345243) (lf 14832345243)) (lf 279255615845777434) (lf 5704933443) (lf 61030076801067)) (node (node (lf 55528894308389) (lf 15301640199) (lf 55528894308389) (lf 55528894308389)) (lf 106115691421873) (lf 16711950553) (lf 15906709713)))) (node (node (node (node (lf 1597573) (lf 141303956185273) (lf 1597573) (lf 1597573)) (node (lf 56628540137507) (lf 1572881) (lf 56628540137507) (lf 56628540137507)) (lf 9445602264933327044768) (lf 68725987057755)) (node (node (lf 1695919) (lf 17248821441) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 138550679928886) (lf 4228259887) (lf 4228259887)) (lf 8486430125394151096454) (lf 140202833862871)) (node (node (lf 10805764233) (lf 3244351) (lf 10805764233) (lf 10805764233)) (node (lf 279253966913945638) (lf 139653010145376) (lf 279253966913945638) (lf 279253966913945638)) (lf 14832771277) (lf 130307766132901)) (node (node (lf 10805829783) (lf 14227767301) (lf 10805829783) (lf 10805829783)) (lf 139100906021037) (lf 119311307415701) (lf 15906726093))) (node (node (node (lf 1613957) (lf 1925307) (lf 1613957) (lf 1613957)) (node (lf 2066251531580122365960) (lf 15704342545) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 111063963566275) (lf 105181121531399715726917660)) (node (node (lf 1812127763) (lf 3293453) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 14362869846) (lf 12819226791) (lf 12819226791)) (lf 110514274869385) (lf 53332690051153)) (node (node (lf 50031738707987) (lf 3342667) (lf 50031738707987) (lf 50031738707987)) (lf 66524279136297) (lf 7449862223) (lf 495452590436827174)) (node (node (lf 15100813471) (lf 16912449541) (lf 15100813471) (lf 15100813471)) (lf 34638576148527) (lf 51682885550102) (lf 69826438324271))) (node (node (node (lf 630801) (lf 1153060608667254972) (lf 630801) (lf 630801)) (node (lf 102816082665643) (lf 15033172008) (lf 102816082665643) (lf 102816082665643)) (lf 117111747289283) (lf 139103322218653)) (node (node (lf 10537312403) (lf 3162395) (lf 10537312403) (lf 10537312403)) (node (lf 3691405347) (lf 136352864600136) (lf 3691405347) (lf 3691405347)) (lf 58829979607107) (lf 141302345474265)) (node (node (lf 1946378261) (lf 3178861) (lf 1946378261) (lf 1946378261)) (lf 34638710399027) (lf 12396644407632502292496) (lf 15638241481)) (node (node (lf 3615787041520735256611) (lf 1572871) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 140200686117023) (lf 15101272279) (lf 140203773452495))) (node (node (node (lf 385041) (lf 17249067261) (lf 385041) (lf 385041)) (node (lf 4094042157) (lf 126455917625396) (lf 4094042157) (lf 4094042157)) (lf 56630151028807) (lf 53332690001951)) (node (node (lf 10256777031044682629126) (lf 3195179) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 270246767524872212) (lf 128657222615126) (lf 270246767524872212) (lf 270246767524872212)) (lf 5436448843) (lf 7181492323)) (node (node (lf 12684861589) (lf 139269) (lf 12684861589) (lf 12684861589)) (lf 33539064504365) (lf 5839151123) (lf 495455339819909162)) (node (node (lf 88255274414894044026257412) (lf 15704342535) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115691389089) (lf 52233044189259) (lf 15906513073)))) (node (node (node (node (lf 1335443) (lf 140754200232120) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 14227767313) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5033730115) (lf 51133398294557)) (node (node (lf 270353) (lf 3195139) (lf 270353) (lf 270353)) (node (lf 7449468971) (lf 116560715481146) (lf 7449468971) (lf 7449468971)) (lf 1646665) (lf 122610245099727)) (node (node (lf 12416458901) (lf 3178821) (lf 12416458901) (lf 12416458901)) (node (lf 279253416822489110) (lf 138553766936676) (lf 279253416822489110) (lf 279253416822489110)) (lf 15906611405) (lf 129757943210148)) (node (node (lf 12819095707) (lf 14630469637) (lf 12819095707) (lf 12819095707)) (lf 139101174472885) (lf 120960776315028) (lf 15906676941))) (node (node (node (lf 319495) (lf 68726792364093) (lf 319495) (lf 319495)) (node (lf 252227970163589128) (lf 16912449553) (lf 252227970163589128) (lf 252227970163589128)) (lf 46734412128323) (lf 123709890977997)) (node (node (lf 5570256915) (lf 3244303) (lf 5570256915) (lf 5570256915)) (node (lf 1450033) (lf 15436611686) (lf 1450033) (lf 1450033)) (lf 128107668906181) (lf 53332622835744)) (node (node (lf 102815008792731) (lf 3162451) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719541) (lf 16040730831) (lf 130857454854342)) (node (node (lf 123708011454621) (lf 139271) (lf 123708011454621) (lf 123708011454621)) (lf 69823216705567) (lf 122609976533143) (lf 13503584176538449985582))) (node (node (node (lf 9887797121271134814212) (lf 8523726910) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361715875) (lf 16643981352) (lf 129204361715875) (lf 129204361715875)) (lf 125907840344261) (lf 8265136760400524181660)) (node (node (lf 117108525670547) (lf 3178785) (lf 117108525670547) (lf 117108525670547)) (node (lf 92484965266054652776169490) (lf 119860995244116) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 113813212455107) (lf 141302345474209)) (node (node (lf 4093911069) (lf 3211631) (lf 4093911069) (lf 4093911069)) (lf 33539064487963) (lf 15101206735) (lf 1925227)) (node (node (lf 93469629776035) (lf 14227767303) (lf 93469629776035) (lf 93469629776035)) (lf 140200551833759) (lf 123709622493385) (lf 16040960209))) (node (node (node (lf 385055) (lf 17249067233) (lf 385055) (lf 385055)) (node (lf 11879686315) (lf 139650057355316) (lf 11879686315) (lf 11879686315)) (lf 98530627489893313900199942) (lf 69825364451415)) (node (node (lf 12282224791) (lf 3211569) (lf 12282224791) (lf 12282224791)) (node (lf 846777897163456660) (lf 123159932829786) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436448837) (lf 7181459491)) (node (node (lf 1302559) (lf 327685) (lf 1302559) (lf 1302559)) (lf 68723570860061) (lf 1744981) (lf 1941613)) (node (node (lf 125906229436579) (lf 16912449543) (lf 125906229436579) (lf 125906229436579)) (lf 141300197744801) (lf 423388948615282762) (lf 1153052362330144976))))) (node (node (node (node (node (lf 548871) (lf 1153051262549885104) (lf 548871) (lf 548871)) (node (lf 1026919682631049348) (lf 1187880) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 141300197728433) (lf 14967087323)) (node (node (lf 1433745) (lf 141304224751809) (lf 1433745) (lf 1433745)) (node (lf 15906250925) (lf 117659958689846) (lf 15906250925) (lf 15906250925)) (lf 127007486189767) (lf 69825364418591)) (node (node (lf 118209782145171) (lf 3227961) (lf 118209782145171) (lf 118209782145171)) (node (lf 846777897163456660) (lf 138553095848026) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315628109) (lf 55531981545509)) (node (node (lf 2080595991) (lf 12214902838) (lf 2080595991) (lf 2080595991)) (lf 106115557187765) (lf 50583239802948) (lf 68726792478765))) (node (node (node (lf 73733) (lf 2072811) (lf 73733) (lf 73733)) (node (lf 819750800901554310) (lf 14630920282) (lf 819750800901554310) (lf 819750800901554310)) (lf 6644359235) (lf 53332555767837)) (node (node (lf 1450129) (lf 3350935) (lf 1450129) (lf 1450129)) (node (lf 11879702699) (lf 126456320278586) (lf 11879702699) (lf 11879702699)) (lf 360328107062231048) (lf 9371954918371161194702)) (node (node (lf 972878685320429716) (lf 3227975) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 104465954168982) (lf 139653412798566) (lf 104465954168982) (lf 104465954168982)) (lf 6376005711) (lf 61029808365639)) (node (node (lf 8191210140627843104918) (lf 15301910628) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7084401006900703232156) (lf 52232641470535) (lf 139104127590573))) (node (node (node (lf 1630343) (lf 68726725247036) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 12214255656) (lf 58827831877675) (lf 58827831877675)) (lf 55531042086981) (lf 121510733455517)) (node (node (lf 1220629) (lf 3195157) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 116561655005256) (lf 12953460909) (lf 12953460909)) (lf 7969930299079227113608) (lf 123710025179345)) (node (node (lf 120407194820755) (lf 3277149) (lf 120407194820755) (lf 120407194820755)) (lf 16711622839) (lf 16040714439) (lf 15638257893)) (node (node (lf 2885984291) (lf 1105960) (lf 2885984291) (lf 2885984291)) (lf 106115691405487) (lf 122060220711062) (lf 17114718439))) (node (node (node (lf 1417349) (lf 17249067199) (lf 1417349) (lf 1417349)) (node (lf 1053944578930204834) (lf 12886376500) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8412670170696942895236) (lf 1826911)) (node (node (lf 117110136348821) (lf 3227941) (lf 117110136348821) (lf 117110136348821)) (node (lf 33538661834773) (lf 136353669906516) (lf 33538661834773) (lf 33538661834773)) (lf 120410416439491) (lf 9445746397716005126304)) (node (node (lf 10805813403) (lf 3252619) (lf 10805813403) (lf 10805813403)) (lf 279256166205636634) (lf 8265082710607389065360) (lf 59930565173291)) (node (node (lf 55528894275619) (lf 14630838362) (lf 55528894275619) (lf 55528894275619)) (lf 9371810785588483047582) (lf 16711885013) (lf 17248936145)))) (node (node (node (node (lf 9518817198302440767492) (lf 6577340466) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239724216359) (lf 12215001142) (lf 30239724216359) (lf 30239724216359)) (lf 9445602264933595545776) (lf 1810525)) (node (node (lf 1695879) (lf 17249018081) (lf 1695879) (lf 1695879)) (node (lf 8707709976289488486564) (lf 126456051843126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023044291) (lf 140202833862875)) (node (node (lf 10134659209) (lf 3277117) (lf 10134659209) (lf 10134659209)) (node (lf 34638307680279) (lf 128657893703776) (lf 34638307680279) (lf 34638307680279)) (lf 14832738507) (lf 55531914428452)) (node (node (lf 6375596055) (lf 1572997) (lf 6375596055) (lf 6375596055)) (lf 103916399665325) (lf 50583239688212) (lf 13429788191944845393964))) (node (node (node (lf 1122437) (lf 2089179) (lf 1122437) (lf 1122437)) (node (lf 31338833174565) (lf 15302008932) (lf 31338833174565) (lf 31338833174565)) (lf 13356277955) (lf 68725718556701)) (node (node (lf 1812111379) (lf 3195149) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 139650460008506) (lf 11745452199) (lf 11745452199)) (lf 43985364615176) (lf 9371954918370892693662)) (node (node (lf 1269787) (lf 3244363) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 138555109113976) (lf 1515577) (lf 1515577)) (lf 7449731147) (lf 60480052543526)) (node (node (lf 106113677910173) (lf 15704563818) (lf 106113677910173) (lf 106113677910173)) (lf 9298010295745849426076) (lf 51682885648454) (lf 61030076833871))) (node (node (node (lf 900799099506311300) (lf 16980484285) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10994736874783114616866) (lf 14227767336) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 112713432342723) (lf 139103322218709)) (node (node (lf 10182836931262867980292) (lf 3211543) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3557187619) (lf 125357748158536) (lf 3557187619) (lf 3557187619)) (lf 1663051) (lf 123710025113761)) (node (node (lf 981886983818403986) (lf 3342687) (lf 981886983818403986) (lf 981886983818403986)) (lf 16711688377) (lf 53331750412361) (lf 15638257865)) (node (node (lf 3422871587) (lf 12214919222) (lf 3422871587) (lf 3422871587)) (lf 106115691372703) (lf 14564384981) (lf 17114718383))) (node (node (node (lf 1679533) (lf 17114587327) (lf 1679533) (lf 1679533)) (node (lf 4094009387) (lf 119858847760436) (lf 4094009387) (lf 4094009387)) (lf 47833655337027) (lf 53332690034719)) (node (node (lf 47832446984211) (lf 3227943) (lf 47832446984211) (lf 47832446984211)) (node (lf 270246767524986900) (lf 123159664394326) (lf 270246767524986900) (lf 270246767524986900)) (lf 1053962173398221003) (lf 7181475939)) (node (node (lf 10805813397) (lf 1105925) (lf 10805813397) (lf 10805813397)) (lf 12819341499) (lf 5704933395) (lf 58830516477995)) (node (node (lf 55528894341157) (lf 15301927012) (lf 55528894341157) (lf 55528894341157)) (lf 106115691421857) (lf 16711885001) (lf 15906709681)))) (node (node (node (node (lf 1204359) (lf 136904835801273) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 1573009) (lf 56628540203047) (lf 56628540203047)) (lf 9445602263833815416992) (lf 53332555816989)) (node (node (lf 927837191354318982) (lf 9482770506747171569856) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449485359) (lf 139650191573046) (lf 7449485359) (lf 7449485359)) (lf 8486466154191170060422) (lf 123710025162911)) (node (node (lf 14563942551) (lf 3277119) (lf 14563942551) (lf 14563942551)) (node (lf 279253966913945622) (lf 126459138850916) (lf 279253966913945622) (lf 279253966913945622)) (lf 15906513101) (lf 128108474179749)) (node (node (lf 12819112095) (lf 14228168788) (lf 12819112095) (lf 12819112095)) (lf 139100906021021) (lf 121510330671253) (lf 15906726061))) (node (node (node (lf 1105927) (lf 1794235) (lf 1105927) (lf 1105927)) (node (lf 252227970163589156) (lf 15704662122) (lf 252227970163589156) (lf 252227970163589156)) (lf 1613893) (lf 105181121517887267174711324)) (node (node (lf 3422740499) (lf 3326221) (lf 3422740499) (lf 3422740499)) (node (lf 16040452263) (lf 14631305306) (lf 16040452263) (lf 16040452263)) (lf 128106595147913) (lf 53332622934096)) (node (node (lf 10404224882845128286226) (lf 3178833) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279119913) (lf 14027448523) (lf 131407277777063)) (node (node (lf 123708011454623) (lf 16912523388) (lf 123708011454623) (lf 123708011454623)) (lf 34638576148511) (lf 423386199232135190) (lf 69826438291535))) (node (node (node (lf 368645) (lf 2089087) (lf 368645) (lf 368645)) (node (lf 102815948431523) (lf 15301640232) (lf 102815948431523) (lf 102815948431523)) (lf 125907840311491) (lf 139103053717709)) (node (node (lf 12147925139) (lf 3195163) (lf 12147925139) (lf 12147925139)) (node (lf 3691405331) (lf 138551887888456) (lf 3691405331) (lf 3691405331)) (lf 12175256455500821782594) (lf 123709890961569)) (node (node (lf 4093878299) (lf 3309933) (lf 4093878299) (lf 4093878299)) (lf 34638710399019) (lf 14027448525) (lf 136904835899593)) (node (node (lf 11208532131) (lf 1572999) (lf 11208532131) (lf 11208532131)) (lf 105015911309471) (lf 136903762043081) (lf 140203773452463))) (node (node (node (lf 647185) (lf 17249067257) (lf 647185) (lf 647185)) (node (lf 4094009381) (lf 128654940913716) (lf 4094009381) (lf 4094009381)) (lf 56630687899719) (lf 69825498701903)) (node (node (lf 10671546515) (lf 3260715) (lf 10671546515) (lf 10671546515)) (node (lf 103916265447589) (lf 136353804124246) (lf 103916265447589) (lf 103916265447589)) (lf 5167996997) (lf 6913024067)) (node (node (lf 14832345237) (lf 1187845) (lf 14832345237) (lf 14832345237)) (lf 33539064504349) (lf 6107586627) (lf 486447590205374506)) (node (node (lf 88255274414894044227608580) (lf 15704580202) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 141300197744825) (lf 52233044189211) (lf 17248886993)))) (node (node (node (node (lf 1597587) (lf 136904768684216) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 14228267092) (lf 100617059360931) (lf 100617059360931)) (lf 5570601027) (lf 68725718605901)) (node (node (lf 401425) (lf 3219847) (lf 401425) (lf 401425)) (node (lf 4228243495) (lf 117660227125306) (lf 4228243495) (lf 4228243495)) (lf 44535120453701) (lf 140202699612375)) (node (node (lf 14563942549) (lf 3195205) (lf 14563942549) (lf 14563942549)) (node (lf 105015777091735) (lf 139653278580836) (lf 105015777091735) (lf 105015777091735)) (lf 8707854109071898132676) (lf 127558718357668)) (node (node (lf 14966579355) (lf 14630821978) (lf 14966579355) (lf 14966579355)) (lf 139101174472877) (lf 118761551593620) (lf 15906676909))) (node (node (node (lf 581639) (lf 8389492828) (lf 581639) (lf 581639)) (node (lf 252227970163572744) (lf 16912621692) (lf 252227970163572744) (lf 252227970163572744)) (lf 55531042021443) (lf 139103322218715)) (node (node (lf 10134659219) (lf 3260687) (lf 10134659219) (lf 10134659219)) (node (lf 1369121227842879504) (lf 15705047146) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 128106595131529) (lf 53332488618016)) (node (node (lf 120407194837147) (lf 3277139) (lf 120407194837147) (lf 120407194837147)) (lf 12416639157) (lf 13893198023) (lf 130857454854310)) (node (node (lf 15101075617) (lf 1187847) (lf 15101075617) (lf 15101075617)) (lf 69823216672815) (lf 122060287959238) (lf 16040943847))) (node (node (node (lf 1286289) (lf 8523595838) (lf 1286289) (lf 1286289)) (node (lf 129205167022243) (lf 16912449576) (lf 129205167022243) (lf 129205167022243)) (lf 125908377215173) (lf 9298167940976811344028)) (node (node (lf 117110136283283) (lf 3211553) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 123159530176596) (lf 1482805) (lf 1482805)) (lf 120410416455883) (lf 123709622460577)) (node (node (lf 4093878293) (lf 3244399) (lf 4093878293) (lf 4093878293)) (lf 34638576115755) (lf 123709085556937) (lf 61030211084387)) (node (node (lf 1351717) (lf 14228185172) (lf 1351717) (lf 1351717)) (lf 7084410014100092207262) (lf 136904298930389) (lf 16040960177))) (node (node (node (lf 647199) (lf 17249067201) (lf 647199) (lf 647199)) (node (lf 11611234469) (lf 102266795671606) (lf 11611234469) (lf 11611234469)) (lf 98531217785703672605851654) (lf 52232909938719)) (node (node (lf 14429708439) (lf 3309873) (lf 14429708439) (lf 14429708439)) (node (lf 103366442524836) (lf 125358956118106) (lf 103366442524836) (lf 103366442524836)) (lf 6241787981) (lf 106993846205060452603936802)) (node (node (lf 2214846491) (lf 1089576) (lf 2214846491) (lf 2214846491)) (lf 68723570810925) (lf 51132995625029) (lf 68726792478821)) (node (node (lf 125906229502117) (lf 16912539772) (lf 125906229502117) (lf 125906229502117)) (lf 106115557171377) (lf 423388948615282714) (lf 1153052362330144944))))) (node (node (node (node (node (lf 286739) (lf 811091) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 12080021521) (lf 1368103) (lf 1368103)) (lf 141300197728417) (lf 14967070923)) (node (node (lf 1695889) (lf 17249050849) (lf 1695889) (lf 1695889)) (node (lf 12684992677) (lf 119858981978166) (lf 12684992677) (lf 12684992677)) (lf 127008023060679) (lf 105784551419033653416149022)) (node (node (lf 118209782210711) (lf 3277113) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 139652607492186) (lf 1499191) (lf 1499191)) (lf 3984911095072614334532) (lf 59930162274341)) (node (node (lf 4228112411) (lf 12482723845) (lf 4228112411) (lf 4228112411)) (lf 106115557187757) (lf 50583239802900) (lf 68726792429645))) (node (node (node (lf 172037) (lf 2072795) (lf 172037) (lf 172037)) (node (lf 1035923583015338118) (lf 15033171985) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 5570650179) (lf 68725987057741)) (node (node (lf 1712273) (lf 3178761) (lf 1712273) (lf 1712273)) (node (lf 11879702695) (lf 128655343566906) (lf 11879702695) (lf 11879702695)) (lf 360328107062231048) (lf 8265145767599913156766)) (node (node (lf 972878684649324680) (lf 3342663) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 101167352037526) (lf 136355146301546) (lf 101167352037526) (lf 101167352037526)) (lf 7449747535) (lf 56631493189671)) (node (node (lf 1318945) (lf 15435874309) (lf 1318945) (lf 1318945)) (lf 9298023808194401697964) (lf 52232641470487) (lf 9298226494919463764140))) (node (node (node (lf 1122313) (lf 17249050861) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 12482723880) (lf 58827831894059) (lf 58827831894059)) (lf 97926090784102505085681668) (lf 139103053766861)) (node (node (lf 46731190509587) (lf 3227925) (lf 46731190509587) (lf 46731190509587)) (node (lf 864788446912544912) (lf 117661166649416) (lf 864788446912544912) (lf 864788446912544912)) (lf 8560262138234951729288) (lf 141302345490649)) (node (node (lf 837756402579759250) (lf 3342685) (lf 837756402579759250) (lf 837756402579759250)) (lf 12953526453) (lf 16040845519) (lf 136904835916005)) (node (node (lf 3422855203) (lf 12080021511) (lf 3422855203) (lf 3422855203)) (lf 106115691405471) (lf 123709622509781) (lf 16040911055))) (node (node (node (lf 1679493) (lf 141304358756543) (lf 1679493) (lf 1679493)) (node (lf 1053944579064422562) (lf 109963242962996) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8412670172895966150788) (lf 53332690034775)) (node (node (lf 7822230220957683957892) (lf 3309861) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 29140480991253) (lf 138552693194836) (lf 29140480991253) (lf 29140480991253)) (lf 129206509461699) (lf 9445746397715736690848)) (node (node (lf 10537361557) (lf 3187075) (lf 10537361557) (lf 10537361557)) (lf 279256166205571098) (lf 5839167571) (lf 59930564976683)) (node (node (lf 29140078370853) (lf 15033171975) (lf 29140078370853) (lf 29140078370853)) (lf 9371806279240076607646) (lf 136904298930377) (lf 16040730801)))) (node (node (node (node (lf 1204357) (lf 2039929) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 12482723857) (lf 56628003282983) (lf 56628003282983)) (lf 9445602264933595545760) (lf 53332555817045)) (node (node (lf 1433759) (lf 17249018049) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 128655075131446) (lf 1433647) (lf 1433647)) (lf 127008023109831) (lf 123710025195679)) (node (node (lf 12416376981) (lf 3309885) (lf 12416376981) (lf 12416376981)) (node (lf 30239992635415) (lf 136354475212896) (lf 30239992635415) (lf 30239992635415)) (lf 15906480331) (lf 59380406452260)) (node (node (lf 6375858207) (lf 13422362629) (lf 6375858207) (lf 6375858207)) (lf 103916399665309) (lf 121510599237829) (lf 15906726117))) (node (node (node (lf 1220741) (lf 2089147) (lf 1220741) (lf 1220741)) (node (lf 22542605918217) (lf 15435874321) (lf 22542605918217) (lf 22542605918217)) (lf 13624713411) (lf 105180088500219139439820828)) (node (node (lf 3422724115) (lf 3244301) (lf 3422724115) (lf 3422724115)) (node (lf 12819226795) (lf 13423345736) (lf 12819226795) (lf 12819226795)) (lf 114912455614661) (lf 9371950412022486253726)) (node (node (lf 50031738724379) (lf 3260747) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339772813353) (lf 139654620758136) (lf 31339772813353) (lf 31339772813353)) (lf 6375989319) (lf 56631426072614)) (node (node (lf 123705863954589) (lf 16643981317) (lf 123705863954589) (lf 123705863954589)) (lf 9298023808193998979228) (lf 51682885648406) (lf 61030076833839))) (node (node (node (lf 237585) (lf 16980353213) (lf 237585) (lf 237585)) (node (lf 10994736881380318609451) (lf 14362001448) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 117111478853827) (lf 123709890928797)) (node (node (lf 10182981046450943836164) (lf 3227927) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3557187603) (lf 126457259802696) (lf 3557187603) (lf 3557187603)) (lf 58829979623499) (lf 141302345490593)) (node (node (lf 1286173) (lf 3228003) (lf 1286173) (lf 1286173)) (lf 1116998273120780468) (lf 53331750395977) (lf 136904835915977)) (node (node (lf 6644097059) (lf 12482723847) (lf 6644097059) (lf 6644097059)) (lf 140200686117047) (lf 123709622509769) (lf 140203773485287))) (node (node (node (lf 918828892453732484) (lf 140203773386943) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315234859) (lf 123157382692916) (lf 7315234859) (lf 7315234859)) (lf 56629748359235) (lf 53332690001999)) (node (node (lf 47832447049751) (lf 3309863) (lf 47832447049751) (lf 47832447049751)) (node (lf 252230719546621972) (lf 125358687682646) (lf 252230719546621972) (lf 252230719546621972)) (lf 1053962173263995074) (lf 6778806339)) (node (node (lf 12684894365) (lf 1089543) (lf 12684894365) (lf 12684894365)) (lf 855787295844155546) (lf 6107619411) (lf 495455339820105802)) (node (node (lf 88253503491431971867082756) (lf 15435874311) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 141300197744829) (lf 9150593986187843240136) (lf 17248919761)))) (node (node (node (node (lf 1335431) (lf 140754200363224) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 13422362641) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1597507) (lf 51133398294605)) (node (node (lf 1187857) (lf 3162371) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 12886425658) (lf 3154468903) (lf 3154468903)) (lf 8486466157489772093574) (lf 140202833862863)) (node (node (lf 14564139159) (lf 3309887) (lf 14564139159) (lf 14564139159)) (node (lf 252231819058266134) (lf 128658162139236) (lf 252231819058266134) (lf 252231819058266134)) (lf 14832738501) (lf 130307497435301)) (node (node (lf 14966595743) (lf 14362001413) (lf 14966595743) (lf 14966595743)) (lf 106115557138605) (lf 120960776315076) (lf 139104127639781))) (node (node (node (lf 73735) (lf 1144052859522465978) (lf 73735) (lf 73735)) (node (lf 216195324652584968) (lf 16643981329) (lf 216195324652584968) (lf 216195324652584968)) (lf 46734143692867) (lf 105181121531399715324264476)) (node (node (lf 5570224147) (lf 3162383) (lf 5570224147) (lf 5570224147)) (node (lf 16040583343) (lf 15033958496) (lf 16040583343) (lf 16040583343)) (lf 119311039013061) (lf 53332622934048)) (node (node (lf 10404368998033204142098) (lf 3211601) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1405154423445291048) (lf 14027448519) (lf 128108608413863)) (node (node (lf 12953329821) (lf 17046683653) (lf 12953329821) (lf 12953329821)) (lf 69823216705591) (lf 122610110881991) (lf 69826438291503))) (node (node (node (lf 630813) (lf 69826438225983) (lf 630813) (lf 630813)) (node (lf 129204227498147) (lf 15435874344) (lf 129204227498147) (lf 129204227498147)) (lf 125908377182403) (lf 139103053717661)) (node (node (lf 14295408787) (lf 3244315) (lf 14295408787) (lf 14295408787)) (node (lf 3959840803) (lf 139651399532616) (lf 3959840803) (lf 3959840803)) (lf 12175328513094859710530) (lf 141302345474257)) (node (node (lf 6241361947) (lf 3342701) (lf 6241361947) (lf 6241361947)) (lf 34638710399003) (lf 123709085573321) (lf 16712016073)) (node (node (lf 11476967587) (lf 13422362631) (lf 11476967587) (lf 11476967587)) (lf 140200551866551) (lf 14564384969) (lf 9372022478413690945710))) (node (node (node (lf 385031) (lf 141304358969569) (lf 385031) (lf 385031)) (node (lf 7315234853) (lf 136351522422836) (lf 7315234853) (lf 7315234853)) (lf 56630687883331) (lf 69825498701855)) (node (node (lf 12282159251) (lf 3309867) (lf 12282159251) (lf 12282159251)) (node (lf 101716973625493) (lf 138552827412566) (lf 101716973625493) (lf 101716973625493)) (lf 6241755211) (lf 6913024035)) (node (node (lf 14832607389) (lf 1089553) (lf 14832607389) (lf 14832607389)) (lf 68723570860085) (lf 6107586579) (lf 495454789460115498)) (node (node (lf 99517413499043) (lf 16643981319) (lf 99517413499043) (lf 99517413499043)) (lf 106115691323553) (lf 51133398278219) (lf 17248886961)))) (node (node (node (node (lf 1597603) (lf 1153058409375531192) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 14362001425) (lf 127005338427555) (lf 127005338427555)) (lf 6644342851) (lf 68725718605853)) (node (node (lf 663569) (lf 3227907) (lf 663569) (lf 663569)) (node (lf 7449468967) (lf 119859250413626) (lf 7449468967) (lf 7449468967)) (lf 40136939708425) (lf 122610245099679)) (node (node (lf 14564139157) (lf 3227973) (lf 14564139157) (lf 14564139157)) (node (lf 101717107859607) (lf 128658296356966) (lf 101717107859607) (lf 101717107859607)) (lf 1695823) (lf 129757741613220)) (node (node (lf 12819095703) (lf 15033171973) (lf 12819095703) (lf 12819095703)) (lf 139101174472861) (lf 120960574849172) (lf 16980484301))) (node (node (node (lf 1122439) (lf 8389492796) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 17046683665) (lf 1400875) (lf 1400875)) (lf 46734412161093) (lf 123709890977949)) (node (node (lf 10403094675) (lf 3293455) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783085) (lf 16644571256) (lf 106114751783085) (lf 106114751783085)) (lf 128107668971721) (lf 123710025212121)) (node (node (lf 102814874558611) (lf 3342675) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297269) (lf 14966972619) (lf 1071984270166769830)) (node (node (lf 8265006124671624773776) (lf 1105937) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823216672799) (lf 122060287959190) (lf 17114718443))) (node (node (node (lf 1417361) (lf 69826371108926) (lf 1417361) (lf 1417361)) (node (lf 837765199746654370) (lf 17046683688) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377247941) (lf 9298167940976811278492)) (node (node (lf 12147990677) (lf 3277089) (lf 12147990677) (lf 12147990677)) (node (lf 31339638579237) (lf 125358553464916) (lf 31339638579237) (lf 31339638579237)) (lf 120410282221763) (lf 9445746397716005191888)) (node (node (lf 6241361941) (lf 3285391) (lf 6241361941) (lf 6241361941)) (lf 34638576115739) (lf 14027432137) (lf 61030211084363)) (node (node (lf 24741763391523) (lf 14362001415) (lf 24741763391523) (lf 24741763391523)) (lf 9371810785588751548590) (lf 15101272277) (lf 17248936169))) (node (node (node (lf 647215) (lf 141304358772929) (lf 647215) (lf 647215)) (node (lf 12684992683) (lf 12886392886) (lf 12684992683) (lf 12684992683)) (lf 118210990497987) (lf 69825364451407)) (node (node (lf 14429905047) (lf 3195187) (lf 14429905047) (lf 14429905047)) (node (lf 103366442524820) (lf 126458467762266) (lf 103366442524820) (lf 103366442524820)) (lf 7315529805) (lf 1876069)) (node (node (lf 2214846487) (lf 12080021509) (lf 2214846487) (lf 2214846487)) (lf 68723570810909) (lf 51132995624981) (lf 59930565189709)) (node (node (lf 810742502000967812) (lf 17046683655) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115557171361) (lf 423388948615217178) (lf 1071986469257216176))))))
set_option maxRecDepth 524288 in
private def p2458783 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xaf447c8899116e23a404080ef04352da64c584b3132e2fcc4c985e3068e03a40718125037a267c0d881a7024e25ec63b89a70052009411c823d040e0a445b489b718222ec460e4b6996d21d0c4ba896d0faa1f4c04a4b6992ea25b45b484b517912ff63e2873a896712cc4c780e90056009c01284a908d6319c4c9858d1722266c2e2868917fa267a259c97b17aa310c5ea85d70966264c4c5897b01d230ac1998983179e0f2c6354c2b93160d1c61544b392f62f542598c4392fe0cd46214bc585de2f141648341130512ce4c5834709652ec60c583111761319e2e685c0988725ec6218c67132531e634886de98ef2eec5f989a3132611742f18b34985703a42eb8c2b134e31ce24385c098bb1d3439e4c2b92f603a4014802518ba260c615832698bb25ec0148025042208e260fc3b1079e307a5e2c0e90052009c1778bad18b921ce5ea80e912ea25b40118873065a31cc4c9897b06660cd44c1897f13162f3c1fd8bf3132e31dc0268bc5025131de4ba896d10e62f544bd83331306262c074833512fe2f3c1e583cd012a175c24185c0978b174c4cf8be7178931ce439832d17aa03a46394c758d22120c2e14c7392f60ccc19a898312fe262c5e780e307de0bfa637c7c70e7521ce637887312fe31a44c180e9175a261c610898a98df21cc4bf8c6913060d044c54c6781d217342df866518cd31a601480271875319e0748029004e00941778bad04720b244c3820713060cac1d883d710ba26da627c77b0e31302e33386b690e7302c6338c6917e6264c07185df133e313c4398982989f03a46278326989b0edc60e487385fe0dc463789b710e626cc4208613189931c64d5877d134531be60e898b076e0e144c34c6d805600945cb4c69932e174c2e6899f13262f9c6344c6b92ea25b45c8899b0b8216fc34f85430129302e63380e918162fcc4c980e3024a262c20382fe981703a40158027132e12cc4c98c0b0b1a267c3118c69936622244c544b381d225d44b6802301c6049c2ce85c109660132633c34713152f265e48c65840e1cf2631c45d0b3931661a5881a98830d2c40c4bd5935e31645ea8c41065a206a630c99318bf2fcc4cb4c5b865a206262cc9af17aa316462d899698bb0b244c38c211305316e62d881b0bca308a62cc5d9103631644bf8029004e0d1461d898297ab2f544d74c43805600a40138c4298b70d344c54c5993162f546068c418bca17ac4c98c41133d315e447881a98ab269c5dd89a298a702041e088bd12be2452485c9691215314623a872a989f25ec1038bc8981f14946074c4d905a266a5f3c02b004e2f9a625c38505f923064a688a5810222944604c4986ee0d92623c56f0cce17f2622c85d0b5612a2620c02b004e3102621c2ef10161622620c58d17fb188c3078bfd136530fe2168492987b1ed442c4c3b85920bba61cc33f103930de332885c986b1e6c0374c338f1e1ffa618c45d0e3130be3cf87a102da01ba616c79b100930ae103823896931e7c5a44c29879e2f3a613c475184b1bac3974c2397e6264a610c3c30649307e4db8c1d8ce2217260dc54510053066243873a982f0acc04a4c158cfe1ec44304c13867e206a608c6750d76303e2938858981b0d2440d4c0b9722266c604c6890b7d301e3ab8816980b10b42cb4c038f561cca600c4590b2d234e4b388d297ff2174299885a97fb209c4cd4bfb810204dc45c8bf992d223525fbc5ad0a6221625fac39b0676103a5f9c02b004e2fb25f8c751102d2fbe22f806e97db159c2c44beb867e0c925f4c7a500dd2f9e311858c97cb075c1304be3891a17125f0c5cb10352f7e1a183cf06492e46015802717212f762e5881697b71d2c40b4bd98e8e20725ebc5d5102d2f56447898a97a719ac42e4bd18cca16fa5e7c33b06492f362e38bcb8d2616fa5e4c029004a08e25e3c69f0b892f1644489b297871e644024bc1873a01ba5dfc88510352ef62e88b8297771bac01580290e192ee63098840976f11cc3954bb58dd61c325d9c55b0dc92ec64b9800112d6020410d88bb11db25944764baf868620625d6c2cb175700a401382ee97530d0c40d4ba7890e2e3a5d2c45d09952e8e23c85ad0a661caa5d0c349173f223c40c4b9d890e1d025cdc8bb124b25944924b998de620325cbc47509512e562b7867908f216b25c9c33b170d2e462b48588971f17242e04b8d8f32214a5c5c87f0b9e1a4c3734b89810222dc44c88f905792e06015802517012e1e1cd8414970b0cfc1934b83911a205a5c0c4a90a4612b247ac95f11e92dfe165837705d52df6164832f05dd2dee221870c96f31bac3854b7790ee17ac40d4b7588be164c181839916e70e5c0374b718ad220325b7c5cb0b7d2db638e871b0a321e740374b6b8e3a1c6c28c846096cb15145b24b698faa151404a4b678dda1df43b74b65856e02525b1c6ed0eed2cee59d800c96c303142c34b5f83ba1c7a5aec0c505dd2d6e221858496b308441894b57913600325a5c00d03da2d2a323c64700dd2d562eb85c096a722e45a8c05b113a22b25a7c8990192225e44b800c969b00345a5c05b112e259c4554b47968e22da5a4c7a100dd2d1e4b38934968b1cbc5854b43876e216a5a0c4870b792cfe2218aca967b13942194b3b8102226c4b488b8967322e40404b3781fe170259ac0e30b392cce53f833114c9) (ReplayFast.packedGroup 6 0x26f405380a5012e0edc1688b4306261ea414f87ff18f61d146a7c77d145934761d88d1c9a8728346998a410da6350c1db8d4d906a28426a5c15b0d6d352637987ab19cd342e02e80611a16351e44c86629a8b0c0c5044d43946234cc52086d310b61eac4188a349a83209c3694d33905a1b4a428c0e90b891b4e34e80a70146017403086d310a2196c69986609a77346c17748519a7619345148a251046290433588509a7f07ac1774499814e02844e080870992132c2278498996b02940518cb49a7b029c052877b0efa1ffc3de8a349a771a74369805d00c234ea672cd0b19ca283269dc0a70146197c44c86e69a731d545d2c0a701422e9269bc46b0b5934d63a98c309a67221c3734d318cd62162649c46b0b791b4e64986d30ba62882697c4350b0934463cc80a7014a20025c3c0a501460d245c346d3944a017403086d30cf6290468888230cc134b63a988049a4f0c4439848bb91760202688c5df1925235623a85b08da7324c512856f0da626f404b860d1a4e29042fd85fd10b221742d685af054214c40c584210166020445c896911aa24ac6968a1d0c9a344451e4d2d998e16140a984f5026a135c1af8769101934ae3a287189a530cd45024d279926017403088230bbe1982649ca2500ba0184514865b0cbe326c2e68a210bc62864306856f0cce16b423a8a311926029c0528d270e8a28b435a88590b5a12743d488010ef61e44644870e9a4f029c0528cef1005214605380a50146216442e87a90762285444488509a4b15bc2d74d23810222f44af88df035134863d4880090a321444004d1f898a286268ec0e90629346e0f58a049a2b028c050834b0bca342267fc0e90b65322e3bd871a90df0dc4420484386ee210234eccff19161a7467f860d142a28f405380a5014634541a38413082a21bc1b888010ef6210a68aca3d014e02945048d1510de0f244008a110ef634661bb88449a2b0294051805f00ba34542084d17946a1efc4004d15905e0eb235fc82f14211a9e3e287bf14621bcc51a469d8d3a1afc04380830c8619343534d13869a206a688c0a7014a216441e87a90ef62002687c6eb193934361b8840a9a17028c050832d066228242e68d0981c604aa683c3b110b934163bd883c8d3b1a7467fccff147a2904332860d014e0294043808310b220f43d4877b10021b0c30286aa9a070f0c5084d01868a04a267fc6bf010e020c321864d0d5533f6379872a999711ac6654cf5818a33d267dc0dd060533e607f8c6699ef038c1a74cf5886a167266ec1eb16f11a76030869d00ba1a4c411865e8d7f018402e8cdd0d7e1a4c34e865a8d7f018402e86bf0c0a196a679c5d918b133c63a5880299df1ea442c4ced8ef61c225cdcb9b010133ae2ea881c99cf08443964ce3859220325e1c1eb05d51afe66e8689144a28742b486c30d7e338c05380a519ce282450a8ceb141a0b244068ced146233bc51a86ed145a1d145e14cef904a338a676c6f3104a28d2675c0a3014233a607f83410251339605180a1065a3392673c6c319c6213c4148a1517270294051808501062e4c1f3841099cb03fc0944b93814a028c5c94ce399ba018402e86630d121982653cca7024133863cc871a99bf159c6404cdd810e020c030805d0c0a198441186ae90a321442084cdb83d62ed266cc6a7105a1ab266bc411142933563d487fe99a70dc41754cd18c1a1b92667c77d0e1533362b3858499971ea43954cc9911e2852663c5670b0d33166288a30998708843a14cc184421d0265fc6ed0e1532f63d5872a997719c442c4cb9867e0bf265bc4750e5d32d61d883b708220e2c5084cb38f561cb2658c33b082932be306859e9913281464481eb194e2822656c4410e1132ae2b888969953134c3014c89940a07ac50481dd05fa0dc450281eb1412322451a8c9f1479329e1a38a14994b221c4294ca3904628f2650c88910a5327e3be883e993b08443974c9b9046290264cc56b0ada2d3264bc6ed0efe11143844c958e96220440c489b92d2226a5abc0e30bdd227644e843d16ad2d4e5a980809927222450a4c9185920c52647c7770ee213e426a4c8d9482322e43e8a1499130e6c50a4c7f814a028c1988c7f1429321e455805a990b19943724c838792104244cc8931429225e44c8896990311d42d64c7f941a0f3c2094c7d88861c2263dc85b10ba14cc33b8c7781021ee445f894b12c130b612282490bfa17ec097813309a6133c5a64b5581fe2d52494c96712510ea6217850b08cd0e9e1d48069074d0c7e0ea831f06012f062b08c2c873f0e7c5e04c6f8a2a144438c4c6d8f92087c39e4c6b8376194c3714c45891e31ba621c51b00de194c3d34c2b8a2e118260fc48d17921cec2e287c90f8e041c04a4bc9803e123439d87410f9208925e2cb090ba22bba439c51708cd19263e488028c8f0b241658a7d105e2a522abc823104e2cbc3358b0289671924323405581d2262c5ea897b00aa0cd44bf8333130630a44db8bcf076212cc4cb802b004a155c622898e8aaf03a44c58bd512f6015419a897f0666260c61489b712ea25b45e783cb079a02541d884b3132e21cc42e8c1f0cca267c0de8557176317a43734b6987360bfa474c4850e75015602a897f131600a40138bc480ab12cc4cb897b16d2263c02a897300520094000896b047208f46368b810522)) (q (ReplayFast.packedGroup 6 0x7a45bc4021933200824e2c995139927064c689c8937f26144e24979936a27024b8c9a1137d25b64d8896c92d326e44b44967935a259a4b2c99112c9257e4c0895e92a326a44a8494f934a253a4a5c97d129525064c48940927f267449f409592f2025249ec979127924ee4bb893a807f00b401f403592de00d248cc02312310136016804c80970264025404981320122025c0370095012601b8048812b25c404a40198032025200bc0170129005600a80948043278401049cd93ba00824e4c9d5004127164e68020938327f401049bf93d200824b6c9f9004125a6500802092cf27d4010496593b200824afc9c9004125464f88020929f27b4010494b938a00824a0c9d1004124fe4f28020927b2704010493b937e0082045c08b004102260448020808b011401040438086008201fc03f004100d601a8020923325b4010408d811a0082020c0410041016e48c805a801b2464006408192960202498c94b126122c64af88b09147257c45148a192be2282497c95f125d1bf64b286fc913f259444f490592ca2412472c96511c9233e4b288ce918f259446348a992ca22a216dc96905b524ae4b48940922325a449548f392d223ca471c96911c523164b488c4917b259c45e48ff92ce2442478c96711e1232e4b388ca8dfb253c37e48bf92a21bf22bcc93d0af122f649d8578916b24fc2bc42db91fe0b6a040c8bf010122c645e808080b722d402d48af915e016a451c8b100b50036451800c91432284006489f913e00326f8c6ed16e12dd60198b749bdf1bac3954c1f8032307a5e4c019179136360228d8c97270e6c5c94c038de6300a6f6c3411b0931ae4458c6a98ff0cb463f4c69866231a2079c03901e50af604e82bc8353026c0d440cf804e033a0f9c02903e507be01481ee83eb00a40fa41f1805207c2078c03901e1085e01d8216843300ec10c421b8076086a23dc03d08f511f601e847c889300ac22444478056111a225c02b0895012e012804a8093009402440d1804e03422a9c09f0aa5154604f8550819b009c0664ceb8eaa33aa6f5c34918952e1e4428b869af7029c6bd4c338e8a30ca61fc045187d30ae0198c2a90e700cc4394491808a124224ac0450929125e022849689270114249446580661192026c03f00991596053856481cf00bc07342c7814a0b1a5b2c04516c908ae021822a844b010c112410980820422230c03308c108160188204837f028c0df4229808608a2113c043044d119e019846688c700cc2314469806611a2100c0310401080e018820283ff00c40ff4d638a16358a6c0cd831b010ea601983a89bd306f43724de78ffa14ec4024de5877a216a6e9c165081d22e629b873a915b375c3d88081117225a44568dd30f0a1e0c02d4de388b61c826f0c56f15b1377e2b086e49bbb1e4c3ca806e9bb7057c42048b7916e02026d1c4751b45376625085b299fb11d467e4dd78c5237561bf88409ba720fc41e837f06fa189c02d4dd185420a7c1894dcf877e373633b885c9b97057c17648b380b6252c4594dc98cf6371e2b785ac9b8b201c3844dc38c262b6a6e0c7fd0a2a200a6dfc1bb082136f63758ade9137226c006491f92ca247a6ddc29305220c4a6dcc0c505d924764b4891c9b6f1ea46dac46b0e7536ce309883c9b6317b440e4daf84261bdc3964dad8cd636ae3d58858968f15445a380809b47368c3954da986e220fa6d3c4e7086536962b78ada9b47201c2d84da190662b8a6cfc8930ac6200a6cec45b0e3130d63ce8c349247259c4914d9b8e161c3c37784469b330b441db83649b2f2d0c53f4d9584420caa6c9c4850e810f860cf81a316dd0f7e1f0808f07bd364623a85b29a9718a46a588409b1f0efc342885c9b1b124429b85450ffd195e32b865500dd362e328865300dd3626035806d0749361e0d183e29b0b0f3407d83249b0720b441a8aac9b032c1c6bfc82f153d2dae5b58d7d80661c726bdc5150ac935e63758c7c9aef110c5644c178086305a6bac02f006616726b9ca9b15322a7c6b8c56916b535be2ea8c069adb0a0c1d24d6b93aa02526b4c2cb059229f26b3c5cb0b35359637586ed163d22de4b388b69ac710bc2754d33805e00cc2cf48ab915634cc52048ab9462350451e8a2d18f61b4c30688ab145218e450e85670b0a110c50c883d0e9a34f2455cd41147a28b463d809712ea18343388841107a1ad435b8cbb183a056c13c877d0f0e303c150805b0f7222ac4acc96712b1358604080f1117a257c4684d5f85960baa6aec3d70655356e43a88169ab31eac65d4d578efa20f268fc0a7014211ac23a8d1e9aa70dc44224d4f8f7a1cea619c0a7014a1ef46194d398bc234e263dc6d3104e353c63d8a391442017403085cb0ba2198a6a7ca3d0da618346a78d531411355643c881a9aa720d44218a109aa3223c5ed4d4f98f628e450a8d43911e303262bc34318ad31ee5108d4118f5335e2e48b4098f728f46998cd718f6203c02e80611132198c44a860d10820dc46a18a111086282419d8d4781c60bfa6a1c8350da5335e6998a41147a029c05280a30c1a335a63dcd33148228f43068c7b014e02940518cd7907a21043bd837110021ea442d83b119ad342e05380a50ef6200440287bd0e8a353c51a4c7b941a28f402e80611a16350c6a38d3314821b4c31c8a290c1a20f46a6877b0e46) (ReplayFast.packedGroup 6 0xd0c40c88250e962c7a741c3b7104a2a3a740c53118ed39fe05986029cfb25843dc4e7b8e9e205a5cdc03d077221642988b9b08f939e604f809b0d7539a64128b2a9c6f2c447348a6e9ae71bb4406492d925a0ec46b98e369cbf17f472f85fa9cef0d142f6881a9ceb2c24577866715f939ce5128019002a005c49f4e6b859639aa72ac99b13c6288c5288b0303d60cd472a4e61889200344904e379c6e3982738c2cb10193986718885d155938de7188e3710ba2ba271bce311c6e217457c4e379c6e21745834e379c6e217458e4e379c6e217453d4e3790ba3984589492d9c6e24b46b9c82315ce2aac5828b1114f22bdc58d86671cc130b66168770925b38c44968aa11536261c4e78aa314c62a7c54e860f0ad235cc2c28cc70bfa17ec24d843d0196032472f4e439c8604d272fc5ad0b5e39bc0c2880d026a0b3444f88d682a305fc05981510269316e1a28818925b38c462d8a69148629bc538897f138e281c5368a6b0c1e15a42c285fd0bf6110c222843d025e04cc2d685291cde203416b889f1cbe24b445784d70f022722737c6eb0de2397a62dc2cb18b62b7c56c8ae715b615bc40686ed1cdb20945714c5b859638c462d89a313d62c245778afd1cd7183c2b7880d0b0a331c2fd841f019213d42d68e6b0a52112448d8923112e1bdc23e4e6b8b5a127435a4e5d8772358272dc8cf1175316e1658e5b0ad239745298a0312f6270c307880d0b0a1bac221870514ae292c72a874f18b539762b48e311cba39845888e698596399e40686ed1ccb20945864e638352228c46f4e618c1e15a4165880d1722161466385fb0dd61bbc37884430192397c2d6492f8352135c49788de9cbf00f4294847d001a249a72ec1eb0ad22bb430789df143e265c165880d1caa1614375832d08862bc4563874f1031396e1658b0515d6159c40686ed1cb320945804e55859620341778d5f0dde1bc406580c906e6225c6438e538c42390622285849c6f38dc72088231659390671b8e411ca6208c5554e539ca6208c5734e539ca6208c53c4e539c72394c72a8823162139562b4860f1caa208c58d4e559caa393a72bc6eb10193956165833503d62fcc2c28445087a203466382eb0de216b435a80cb01920dcc01e809f1699394e4118af69c8338dc7238e4115422a7c3338a9c9c8339045378e5194da199c5354e4185963902727c82314b9391e56e8adb0cce2b62720c8711c7215a44068e411612199c5774e418dd61bb4720866716161f3c5864e4195e61f3c5784e3990462c1271bce311ca2393c7288e311c6e2a8454d89cf141e298c54f8a9d0c1e15a46988cc70bfa17ec2d7885d0d6a032c0648e469c6f39447188e371c720d047204e519c622cbc58e8b13136e27fc51f8a5f155a2be45748b0714f607ac2b7860f066a0b2c2c2880d088a10f42c382eb0bfa1bc4056815306e62d32720ce411c9f2b9458789f7146e2c0c7258aa89c9b236c0d44e4b90ba0eec1dc8e498ad2183c35a86b7181e22c446f81a902a217f2720ce4115422a6c4e78a0f153e2a7430785691a62161c2fe85fb0b5e217435a86b702b202b4723c185026a14841508e4397f22ce2720ce411c86294c52a8a4d1486293c52882cb0ade39164e1897b140621741dd83b90c1e20342c385fd0bf61bbc37886b5015a148459d4e43866a29a45378a6d0c1e15a469885fd10ba04c41dc8e429c8338dc42e885907760ee472182cb175a39045298a55149a280c4e18a4f14a215bc2d6860f0bf616bc40685310b0a161c20d80ab0de22cea721ca6914de271c5038a6d14d6183c2b485ad0b0e1adc2fe853102b202b459c88c50199390642e83b9077621641658e4115be27ac5158b0915de2bf42b785ad0c1e20342fd85310d6a10a43b484f31672244426b4e41975a0b2c42e83b9077607ac175837106ea0dcc207840d034e0aec11a823d040e00ec04c832901d2390456d8d2515b1390671f8afb15da15a42d74e3f8d6e30443108b529c6f38dc71eca49066a299271bc85d156229245328ab715722acc55a85671c6d38ee71d8333066a298271dca430662291271ccdfb10ba2a0c5428a89148a29845458a870ace0cd471bc2cb03d6183c1758e3586ae17f2718ce311c662bec33d8aec9c6719ac3388aea9c632c4c57c8667160d155e2ab8b0e9c5f0b441894e2d961e184c5814e2b8d421a8c00c4e298a72150c2644e2781ca0e6417f4e25951e1df45454e239626184c5834e21986a01bc22f871e9c3f0ac415a81da9c3b087c3a14e1b95222aa46fd8b2e9c331d4c38c4e178e9a1cea70ac5430a7e10ca709c06700c6197c6994e11808a01042e04cb38de632ca707cb0d0c262c02706ce09152d382e1db8a7e9c1337ec53f4e059c0a381e595877d163938165958dfd1639380e6b28e018efa1c226ffc967129e37f637687089afb00c46be4dfb876e21726fccb1d14be2c946878a949bef023c35646a9806200bc18046a58d5202443524df5814201324fecb090c262bf24e6c9cd13fa20f26f9c59d02ea165a500c105064927f641f837714de184c53649f9927e184c4b849e1803627824fac06b028d27c602280430e8527b6406872f13d316a418b49d183ae27424f2c1eb16fd278606e89dd86020bfc1438200939b273441e49d98e9e20724eac7551039274613e81fe939b2a843098a9e9393))) (q (q (ReplayFast.packedGroup 6 0x6a435e4e3785961bcc40685770aea2fc439687af1176227c12481e103a52fc6107820b167524b65f886fd1c6e2cbc5898a5f166229ec4128b2b1db224b453d8335059629044dc87990e3607741758ac306e2214c30686570d6a0b142a58804925b2cbc52f8b2515861bcc165892d0e561cb4235821119f22a52496c799066a29044dc87a90b9a24b430686570d6a0b142a588009db31d1477a8e7f8e8a39fa742c5cd0b2d39fe5208ee9158538de37e8e37162220945868e7f1b562c2a73fc745145221643d48ab718323ba271bcbf10dfa38dc6fd8a9310ba0ec47708ac09c6f39fc536882514ea38dc76c4e7f9dc639fc7424ee78c223bda742c8590f521eac3cc8d110ff61ff474282c51afa3b9a73fce7f1dc53bde2a786b49cff217442c83b10f521eac73f8e851d1e0cd468882cb0b9a35d4496860d0cae213c35b82c5034e104277accd7174e30642a381a10d553ba66be8799188a1c64775845f100a0e7c162865710a53b8e77188590f523ba4779cc190e76123c7758eec9de31c7438c8eef851207fa776c7990ff53bae63785649dd321643d489a914622aec3cc87fb0ffa0b14773c65718de0e7c429492d925a166a771c7451dc53b962cb885308be0e7a771cabb10ba37ec1d88a8d1dc30d0476fc0ff06493b761b981e705d53b4e11e823b0386086a735c92312352fc637e85cb17e1392e26b8929190d24b62cb80c50e220bb41b888528dfb38c449686fd1cd62b9c5828b1113f628ec7258b309d9f1d445d74e6b8dfe38c47678b13136e27fc57c8ae9160e39ac53d4ecf9c623b3c56c8a1f13be2bac7258aec9d9f38c476988251d9e29d476ccdfb10b229843d487ab14ca3b645394ecf9c623b4c41282cb1dbe15bc7678b0d17323b745854edf85962b6c580856717322bfc76ec5ad1daf36dc42c4ecf859637ec42c87a91d9e3b5c76dca8315623b663cc87fd0e7a1c6c162822103fd3b3e7678ed78c1e1e643fd8ed58a961ad2769ced314de29b471b8e949da70b2c76a856f1da620342d688590e4a1d145854ed595b6159c40685ad10b21c943a28afe9da70b2c2b7885d1da60eec1dc87231732209476789f314663922769c2cb10ba0eec1dc88250e8a3b3c51789ef1c913b461a68ac29d9f2b6c766cae11d972b8c764c56f17313b1e1a68ab49cf717b473d4ec5844a007c0ea8b6a9d7b183c2c346fd925a3af437e4ec39bf62a4a75ec7511d793b0609b80cf118e235a75fc3b706293af62f288169d7715142484eb9869a208275bc82515a13ad64128b1e9d671d1c39d4eaf8ea21c6a37ec57b125a1bfc71886fd160a2c4453c8b2d15ee2974598856f0596109440646fd8dfa29ec5378a6d14ca2604504882514ea38dc3cc871b0e32117c1cf88531a62195c3d482810ff938de69887ab0e8a29ca37ece310dfa2be4583856f059620342d6846b158639a43798b251c6e1e6438d873b0e8207547594e378de61d1459246fd9c621bf442c87a9104a2bcc3d58e3715e11bf67188eaf0dfa21643d4882514b21bcc71b8a568dfb38c437e8eae9d671e643e3871b0e3207fc22e845f058a15944024eb18e8a1cea37ec8070dfe21643d48e7f0dfa209458086f315fe16b4733c7451b691bf619a8bad10ba0ee41dd8859100e15ec21289e7144e209458686f90df61da43d88603117604cc44f4425866a2eb442e83b90776216440385ad0b5e39e401e84250e4a14c474488bb03c2399c37e4eaf85963abc7418a509d5f0b2c406856f0ae215cc4cd89e31446217442c83bb07721ea44128b010f561ec457f88bb0e8a227c39e81e104923ab610381d29cff21643d48ea10f562c8471bc7990e8a1c643fd873b08ba117c29b8564925b38c43528351125a38dc58d8a71163a39fc57e4ea39bf621645458ab90686209440c8b170f561d2c58a4e7f95de15bc1658b09145627ac52a89a30af620342d685af10ba2164298842503160ee445d8e89104a078458b8e67913e1da473f4e378d4a0d44496857b1c6238dc7338b05162229e44d98af714ba2cc42b781eb1d45399e7188e6715ea2be45278997143e277c535833503d60b2c41282eb10ba2164579837506e60eec1dc86ed0f623a5e3858b390efe2d42733ce311cce29ec537897f138e281c536856f1d2e34c440682d705b216b42d7885d0a62062c1dc835f1176180c210889e9ccf38c41658e671d4a2c1c4cd89e31446294458181eb066a2094580870b05d63aae42e88590f621dfc3c083751d530eec753c3b916a53a961658e838ade2032733ce671c621bb47348e590dda3a0c7474ea38b5a16bc744885c9d4320945934e8383d61bb4403857b104a21744d585ad1d1216ba733c2cb15f615bc7334e379c6238dc7458ab29c6f38dc7458ab49c6f15bc7418e369d3f3a2c5324e9d9d162b0a74dc5e51d330d1440d4e839d0629ec53c8c1d076e29845328343104a206453a88590f561d2c5394e978dda3a564128a749d2704cc5a64e8f904a2962741ce831d1e3a4660e8b309d1f0b2c2b7880d0dda21747344e8d95823a2e2f28d129d070b2c2b78e8310193a260c58e79007a0ee442c8531116222dc46488df1d1217f435b812f03513a2616586150c22321c1b982f10156033a741c6eb1d062cc459183b715822a4c1a18e878e962062741c6ed1cd21bb43758e831d0b209455e4e839d06) (ReplayFast.packedGroup 6 0x1ec459188b70e8a23e439e82bd040e08d2788c8591e2230f43d88b2316523c563c78f089e2328ec4fd88b711b63c42789c78f0e3d26d63d489b50f563c3459180db0e8a1cf438e822108ae010a788c5f11e1f06a431a4f0d947a26d43d58b23186a3c263a2871a9d472cb44d98a3b13f63a8c782c83116513ba6376877f0ee13a5e37687b31d2d3b760f58d5e9db707ac3874e8d800a209c7464ec78dd63b1a746ce8d15cd18d64d98a3b0d6e1aec27e805b128e18d2763c74b16452fee14d8bfa84330e7c55840058432001453d8ec714f13b462438b549d8f29a45378a6d0c1e15a433585fd0bf6217442c835f101a20943b48a748dfb0d7c2fe44f3926a1542002c219000a2c442798b0f15ba2bec2b48b130dfa3b1c2c38afb0d0219fc56e856901923b42724c6810cfe3be47244ed1944e267c4f382cb101a161420f8e651c931bec44d8e4916713b1e56e8afb14a61bf472a8335144e267c4f38b1305963b1c17683751d4d3b1e56e8afb14a61bf472a8a27133e279c58980cb1d4f15a42c285fd0bf6217442c813109ea14b475346fd94a63954513899f13ce2c4c30b861b16a21bf433f8681104a2ce45868e49877232a63d9885a8dfb289c4f38b1310ba216441283bb07722c343d88b388a43185c72044f3800a1bf47508ab6800b0b2c10c86fd000a26dc4ff8a3f14be2cc45748b070ad2183c2798b2f101a161c2c28e550196032420f85210cda209459586fb1142225c46f8edb190d148620f85fb0d6a13d42908c871252225c37d84d689e71764768881a800b086437e8ca91d8e001433586770cea2b6c4cd89e314462c147248afd1e0a2ce445d88b711b623e42798e551cda16142c380cb16a23b6e27d8ed89cdb18943108b509cab0cd4722c2cb1db913ce4548adb1446278c4cd83350596201c2b5856d113e07841778d5f019615fc1b981a916a21af42a5854f09e62b2402582bd0ea608cc4128eed03962c043d48776800b32a47368859000a392457e8b050f52209458087ab1c8a2bfa724c335101e0b2c0f58e55125f0bbc2c0c8070b021c32002c85d07720eec73c8859059615a43078e49101a17ec2c285870d6e001403c876909ea032c4974e6d99522b9c6fd88591db639b456f4edb8f52209457187ab15c21d1476d4e6d93b6286c4c98ea31cd93b1e774866b1d8e2c0a782c3b910b61ecc72c4ef383c2079c64c4ec78cd61764763881a9dd321741d883511dd2386c7708abe9dd30d442ec881b1d320d347064ec38ad615b444b4ea18bb2344a74ac5690c1e2d6a654c2cb14ba293452885690cd621643d48ca914aa209452c8b9914ae39163a28ef2995319ac2b48e44925b03fc09242198dfa24b410c8b1114a62c2453781eb059632a45878335104a2c343768f029953172c40d8e65065a172c1658f0914a508664968ee9043229c453c8a6d1d2a19ac5218a650dda281c4e3897f10ba37ec42c83b107760ee453087b1117632a416b81e30492074c1038341064532a6747880b05b20d7c654889e9d1f3be440688bd8aee227a10ccee9125a1bf410c88bd1d1e3b0c75081eb066a0b2c175885d06ae3c1458285cd19e93c2e0f586eb19ba30f43868b390a062d4267ac2ef018a166c67a860d100e17f2782c1eb066a173417780c50b3633d430688070bfa39623c6c78d00b6255a747ce8f1d872c6c75ac825162d3a3e7478ea18cd639645824e8f9d1e3a845968ec316453a867508eb51d87172c5ed4e8f9bf63a3c5968ac11526172c5d44e8f9d421bac0f582cb1e0922f610c8e8f14b90866774892d117a2954528866b138625ec5018dad1e160c1c6988ec30f6623b410c86ed0596203477c8577113e079412481d29e1737ec5224ec38cd634c43d987b111763aae1dd885c917b3ba449686fd117a2c1458d866b158226cc51d89fb1d462cb42e5881b06863b0a751c1eb0dda0cd43858eab1abd22f616588bd1d4619ac57e8b030dda07ac782c5cb10360cb467a4ef5945e27bc5a94ea3917a3a8c77a832d065e2f8455f8a910b9a03fc77f85c10a8637b43554ef583d61bb41658f029d473a8c58c48bd859615ec2d183351dea19ac57e899b14461bb40f5880d0e161c3417582ef01621dfc3c0841d06ea22f46434ef59e0a172419a82cb10b21eac77a8f098dda3c1e0f58cf49deb2c543a68ef49e0b0cd4165857b0b4621746fd885907760ee43d88f0515fa278c5118ac90dda07ac458880d0e1a0bbc05884390af13c161d88f05066a0b2c37681eb0e160bac3bd875f06e20d5c429860d0bfd3c165458ee115713ba64968ee9160d3c0e2e68cf49dd329ec5988ee91d3a2cba67ac70d19ea0bba780c0c50b393ba61658b1d14be07ac51f89b70af60cd417782eb1cd20dd41b986ed0e1620343bf8577144b22bc46380ce925b1bf44968665144a2c4c4f38b11133e289c5298afb14de209433f8681161a3ba466b8e3716153ba65148a27133e279c71b8b0b0e8a3ba455b4eff8b9a39fe07f85be944b24b433286fd1cfe19ac58288251602289466b85c915fe324e3d586f319261caa512ca25104a2c0477f8aff0e8a3ba455a4eff8f561bcc3958efd88d63bee2e685bc9cff24b433286fd136e27fc51f8a5f16622c1c53d88250cd219b45958e7f19ae38dc5924e7f94be28fc4ff89b71c6e39fc5924ef98df23b8e2ba880c9db3)) (q (ReplayFast.packedGroup 6 0x20c452c4fa38a623e862d985ad016e03c27cfc6650ce23bfc5274f8b87720eec4e1897b14060ddc4218dd7107e357c31382771f213e267a980051f123e2c74d8e8b1c153e2e5588ea11f162b627cec0ab0ae616ba7c8cb511f222ce27c5c67115620edc5418a1b13263e2c1dc83bb06ee210c6eb883f0c4e3e745a88f649f3b1e247678ade9f370b144024f998f562c827c4c0051ea63e2419a8f7f15c93e5e062859a9f2b237459c81a90a9a1aea7c9c1b102413dfe1db8a911f0a28dc4fb89af07720eec7bf4f899ece3e245098e8b14353e4633a8f23181e189c73186ba9f1f1d941264f8d840e0caa7c5c9d31d16276a7c4c5f11086189c3068377107e375c1dc83bb05962eac6af8e4505da3dbc7b581e1190e03144ed836911e2359c12689df0ec232ea7c3c0ff024d3e1633286711dfe2bd27b3c8430c1a3d9c7c1c2cb06ee286c76e8a2b0132027c17680c50b3e10d422e8f81895a285a7bfc859115a3db27b7c8430c4e375c1dc83bb05960ddc6af8e451ed607845a888b306d22ce447b8675049a22b442c4f679ede3d9a7b9c3b907763dca7b7c2cb0ce23df45d58f6e9efb00f401c85b29edf210c3138dd71edd3dee22e85969ef3357c7228f7783c22d327b7c67107720eec7b74f758ae602cc2d74f679086189c6eb83b907763d9c4cb89df1ee739145a88b390cea3d927b3c3b707623dcc7b389d31dc2272a7b9c98b1dc2260a7b8c4570b2d3dae1658e4505da228c05688d9026d3d9e421860d076e0b2c1bb8f6b07760ee46eb88430c4e3d9c7b7cf651c8a2d427b6c831164d3dae54185cd1ed336e42cd4579800e002c2bc4f6591ba3d9459c4f6787720eec33286751dfe2ce45728e5516a13d9660781a90d753d4e0028f531e922c4a7b1c1810d6d3d4e0028f531e923d7a7b0c85b05960ddc14d83629ebf0b2c1bb883f06c6216c3b0883116193d763b5824c9eb7032c1784f53800a0eec1db83b91ea63d2455b8ea1156e2a241bb8ecf1612210c315862d15da289c4cf89e7107e1e2464388b7156e2ebc3a58f5716152fde3418bf69eb314c42d64f578d0630f240fc757103d3d563c4878716993d4e7a98f4914a53d4e1dc83bb0be23d244f3899f144e2c3c7a5c33505960ddc421883f1caa357c78782ed0a0a0784064857f190e22bc44f880d11a623c437c8137049a0da27a4c62310853c8e33a8f22839f22dc7a48b38800b00140e78f4a9ea31bb453a40c7916e2ce47368f2f0b0e1614222843d190e031c44d4f4f8e9a30627a6c6eb16f53d2e4138a789e93321c21d889a9e8f244459c489d9e8a203438682d711393d1637886ef11353cc63388f10839f00140e7882716211ae63d58b0c839f001435c8f45039e2cc2797c56b0ada226a763c1d904bd073e52e81cf065e0cd45968ac115260b2c7508baf15ee159c3a88ec7163539761dd8e5c9d8f3b1c4064ead888616220e7c5f1039e29725e8c0e917a1073e56089b3147627ec45f8d5f136628ec72289fb117e23e41dc83bb1e1e38fc33a8b391cda22dc64388a71e5e0edc549834107620b2c1b88ead101a10340e782bb0466161421f804a917f391478781e1117e3cc41dd83b910ae38fa756c56715ee201c7228f0f136628ec4fd82cb11f20ec41dd83b707720d5471f8a930cea0d0407f8f2f1d5a0ca27a2c82700093d0e230871e9e83159c57c4f3f9e4a08842e2869b1e0931ce2eb8c729e4b08842478f049c7f3c940d48e3e91f30b2c17780c91c8a3c3c5d5885b10ba19dc33a8f371e5e22dc59c88a711b623e46438bf91cda06a409b86bd06d6153c0e5804b057a08ca79ec099013a08f279dc34108193ce62218585100e2dea79bc295053e08d2799c29b16a522fe42e86750cee216c78781e100520b2c79981e703c207ac01482cb0c4239b477988b3167220343d987b7053622fc20f836305d21622799cf2b1e6615ac2c28f35883e2032799c8a1113e236445d813705360daa798cf0f10b2216c33b867507723cbe45b88bb1672321c736843b1e56227a796ce451e1e262c4e98a1310b6365c1dc88b71672236c6438e6d035203fc35e85bf0a9e175c5574f2b8ada03242c3443b8ad610ec2c24f29862a374472dce5b01e53c9e21a871e9e4b236c46e88b71cda3c8e60786b4893b127435d4e77930a39dc4c84f219d422bca78fc4430e1d3c763768af29e37110c2c64f199d42266278bc5d91d313c462b385ae9e1f0b2c1ba8e8d81960bb235cc0051d1a209c35c8b309e1b065c2084f058032005402146b98d7208be52e8b2d0ce219d433b8665066a39541658f0510ae08bc1ba82ed02a60d92117caf714ba2cb419a8a3b13f62b9c11782ef1e1a2a4c18a8dd101562ce446280ce9e1b2bdc77f8ae6845f1ea452e8b2d066a26cc51d89fb1dfe2a4c1898dd1040e08441178b3916462d4466b874315aa11ac2a784aa9e0b2bdc5738b431dfe2a4a751c77109f21dda35cca5d165a3a8c35c8b1a9ddf1c7438c81d51ddd1ae652e833510ba0ee41dd88591caa17c451d89fb05963c1478882eb05da078435c8f0d16523c3c59c8c3d1e2a2c8a787cbf911e609341b480ad026d3c3651d89fb0be21ec445b88db1e1d1ae642e83b90776216451d89fb029e057c0a981591e1a0da435c824d181e23cc59c4f1190ba0ee41dd83751e213c1652e81dd1e0a1ea451d89fb0f56) (ReplayFast.packedGroup 6 0x2a4c42e83b10af617c431a8edf15ed18d619a8a3b13f621741dc83bb10b237ec72a8e4d0c6a06a446d88cb1f4622da4e6c7b11d2d26d606282ef03ba07ac4da8b1a884b00142128fe28d4b3b7c3524425800a08bc212885d076237ec7fc8be1104e1a944e68edf0682284c4c58f73866a21741dc83bb1c9a3dcc30886b71e46348a7f7c6bb09fa1ada744c2230e85109619a822f10ba1acc2bd82cb000a209c7f789cd0ade20342128bad0b5a16bc0f58e889feb08741914e4d90ba0ee41dd82cb06ea39b472682ec845f1acc2bd8ff5045d3fe64448a7e9fef08447174ff58cd6001441389cc9fe707847f8c0cf05dd3fbe4448fed95663bfc7054e6d859639b274bc1eb1d2d38d653f8eff15651ace00286b31c6a2c427f3ce3500093f863a48c189ecb1bc4377850516992fee16582ed06ca0d8c064818917f538d64448ab68d6700143598e351fc23f9a71ac66b160a27364448ab48d6700144e686b31fce38d47b24e6d86ea372a71ac6251d3e21741dc83bb066a39545d68e791c691ace359882714b922fe1b5836504da0a6c7368b388d673d942f886b3117e28ec47cc889142522fe74f867505960cd472a8bad1cda22fc1db89cb1fb51ace35986710cca38fc47c8099143e03fc2df85c50bae3fae23584ab142d38fe4138b2c91f319d42f883351caa2eb473688f91fb6209c4fd49cd800a0d444e68feb1bf6386c5228a83141638fa7f5c2cb0cee19d43388feb1406270c52d8a4d148a38ec1db8b431e563ca27f5cf651fbe17c474f82cb1fd622fe45f803900760c6c4e548bf866a2eb445f4feb876e382c4448a929fd3078417749cd800a27347f3cfe314b93f9672e85ae9fc7222452449cd800a27347f0cf651cf23a7c71fc85d07720eec19a8e551e5a2eb471ace351c7d273600289cd1ecb2b9c4448ab0939b00144e68f651fbf027c04d86bc9ecb17c474f88f9866a2eb471a88bf866a22fc47c4f2d866a3c3a74fcb2d11122afa4e6c671139a2bdc4448ab2939b2734196834110ae19d433b86651e5938d64fd8be19112274a4e6c3b11dbd00160028be114f638d45378a6d0cd621741dc83bb0c260d444e6884104f20dec50389c712fe3b645374e3597c2001453d8e3514d23a7c7b24fdd86f220fc13783629fb70eec1dc8b389fb31e244e44ebf85a23afa7ebc3cb1f913d965f080051eca29ea7e0c85d07720eec420883d0d6a3c8c1bc84ff16a53d9653b8e3514d2281c4e3897f14de3f0431386291fae21741dd83b91eca2d44711c379107e1e147114fd78cca19c453585cd1dfe298471d8fd585a20edc18a80e90b7d3f0653b8e3514d2281c4e3897f14de210441e837906f63f0442e83bb07723b627e0ca07138e25fc33286770ce229ac77f8a611c760b445a18dd11db138d67e08a6d0ad229bc335862310ba38d442045098a1215927e8c841107a0de41bd8ed89f93282400a8019002e257a7e0ca6f0c4620f4791884106f20dec7e0885d0cee216c50389c712fe3b643d98e229db33c8c45b8f9111b613fc76c4fc1940e271c4bf83bb07722ce45a887831c4720c453a4be1800a2f847e08e2310853f065f080051fa23f1c19a832f17c200147e08afb15122c3c74d8fcb15b93f067e3832f17c200147e08fd51ea63f227eacfc7066a00145f08fd29b87188c6e14fd39c5a210a7e3cbe1000a3f1c7e8ca531f9f3d4c5284fc797c200147e38fb79f6e2bec7e6c3770596210c2fac3650bea21727e5c61910853ede1bb8d5f03c20b2c1768e451dba2bec513899f13ce0d444e688430a0a187c45988f712aa3edc7bc8ef90f153f1e5f080051f8e3d4c7d3c99b14463e9a726ce791e461adc45b81591c993f2674d8a869f8f3d4c7b7ca2313c6266c7b74fc589ae24cc02d89bb00193f067a48adb1ea7184c4214be19ea62f8452f8ae91f820cbc19a8a951d362cba7e0cf5317c2297c58980051f823f0a0c2c185016604da7e1c84306ee0b2c1768e451bae28fc4db8627115e231c1b280ad019d3f067a98be114be2c4c7dc80049f7f20c45954fbd852608ea337c18f0cde2ce27ddc1871ed53ee61bb88431bae20fc3138377059628fc4db8d5f1c8a0bb40f088af1166231c47b80cf1f6f02b40588369101a0a647c74be19ea617c40028be114a62b7455b8fb9066a3eda7dccab715ba3eac7dbce8b161d3eb631788a312893eae1bb8a27133e0b2c421883f1b963e26282862f128e395402d4be19ea600147c48fab149a3eb45f0885c9f67005c4a54be1865a19c45278f9f17c2296a7cfcf9f1c753eb642e86750cee375c4e1897b14063cce1bb8843107e189c1658d5f06c6216c13b8f329f573eac7d6832d065e0cd47d9885c9f6b005c4b64fb39f0a3ebe2f2881a9f0b3e145484fad9f563e0c7b0c85d1086183416583770ce23eb45d58f61143e36e46b34f619bae0b2c7b08039062a272a7d6c6710cca3eb47d78eff143d3ebe33886651bae3d8477f89de9f073ebc2f888430c1a3e0c7d389af1f6331a44c14faf8be2210c3068f8310ba19943388fa71f5b3bfc4cb4fab9f563ea27b0c6750cee210c3138e4516a23d8459c4fab983a2b647508ab09f53286c4c985f115ca0cd47d3c2cb06ee210c6eb836510ba189c33b8f6a9f133d4c0028f891f4d3bde3138ef69f4f0edc1dc83bb149a3e965228f9f10b2270c4bd8a03115a)))) (q (q (q (ReplayFast.packedGroup 6 0x141a785c88720261a744298b4901c2166a75bc4cf1d51273619a8baa936b25bc4de89fb13b6274c443864d10a62d242cd863182da10443f986e88a0f0ec41db83711fca21641ab837306ea0cd416585070c623f6c75488c5084a15dc2ba80cf1fd2226a318c3350f6214b430185ff0ade1834318892d83d63e5a318ceb7093637d482d888710a61e6475a450787620edc1b88fe510b20dcc1ba833507760b2c358892d209a3f6c49586310a0e3c2c4e6904f20b226d45494f0b87720eec452896310b20dcc1ba83710f723c2c8284fe595ce2a0c5588b9b910e4062283c37307720eec04088fd057a0dd47548335076e0b2c7f9904f018a0bbc0f088590f560ee41dd88bb11da22c446883b71f423f945cd889f0ae63b4c40684a1093e1d743b485069fcb0edc00485711fc93fce45888d1114a258c42c87b9202a3c2c7fc84751f4124b642c8371066a0edc1dd82cb0f6214c47f9905103d60bbc062901515262b044968af6a0a30edc828849b202a37d482dca931582414e8088af69fe70dd419a82cb1f4216b446688d10ae615c44628ff311413ade8298eb71ef63ad2828d051209a3fe482cc88710a6209c3cc8afc9ff32c1458d8ff915a9415e10d9055857a08d2829cb1b1ef62b52828cae7104e2b6a827c59b209b193431c8b049f2f3e5c177426b838a09ac126504b88fa16c2824c1c903e1411e55a9041150d41164488e8aa0872ac4541904191222ea281fc3630ec2216a81ec84306ee20fc28283351cda0eec1dc8ea90cfe3d2c7c4492d837a24b281dc60d108540e630e861f1d5124b61a0892c9fa715bc42185ad10b2057c30e847508e23f4a81bc1bd0dc540d62b38a4ca06712c42168462a06340ac59c502f8c72166a460c8c10d0d40b61b88d5ea0573d1440650298d2a1a447825027886a4096062858897370eec5cd5023806e00ec4f5902183d608e280fc0c5203b177c2cd50038146029c63d86e49dcb199477282cb17561ac4412901515a227cc5198ae30cfe1a0478790029dcb193477280a3014e1b92772c82515e626b42e38ee518d62fa63d18be8a0373cf40f58a2aa03306f480bc341081d4056412882716013b963268ee4a01f10fc251469d8d3a403a809c02f0066265432685a08d3b028c053869d0dd140460de85d319d1403e05180a70dcd4036326859aa01700f401c85b0a013229c0254291847a08e414882bca00f016c49c50058c0617ec099812f0c2e2d327adc2cb06ea3d6a801c8b116722524343856916a2400621f86170b093ffe19a8abe9ffb2aec66b8ab29ff7176c7fcc6391ef52d062e78b40800b00147cf8e23111e29927f6c72b100e16b27e8c74b10393f3e3148fc386f621027dccd4b1dee321a711cfb910723e7c53d8a07138e25fc537800514ee22547118fc30cca19dc33a867114d6216c7e78a611c760b4418a80e90b7e22fc2e68a689f9f19c453586770cca281c4e3897f1f9e1edc77f8fd09f9f3f3c5394fd194d2188c7e84fc390ba388e5378e230ce23f0c5354fe784ee20fa7f1c379107d388e1dc83bb140e271c4bf8a6f1fc6352c7e08ef70c2629b47118f909fc7299c1dc83bb140e271c4bf8a6f1a963f0430686270c463e4453483790bc620fc7bd878914e13f5e11d823904e20af27e9c3b907762294754896306f21ee43c2883e917f0b4418a8f290ada02ac05988bf0b0d3f3e07f8fcf091e17127e7c3411dbe0f347eb4fc387620edc7708a609f77175c73f4fb99f3e0014532888914f13ede37b820b0e593eae2cb8fa9885e142c2314fa78e9230c27cfc005045e3e7c52f8ac31f4e223c5974fa796260cd47a48fb91f853e962b485849f471be444f4f9f845e2cc4002888915853e3e2368f8a9ee7232c44b846d1f413dbe062859e96bb07745ae4f618b9a166a74fc6430b3508be002822f17c2223c55b41d183a23e3a4eac5ed13a938d645988f706ee0b2c74f4d378ace34da5f0c22f17c200144478a4897c32f8411780051c6a223c7a48ab09d3f2dfc7dd8f729c6b2f841178e9f1ede19943388fed1ec20cbc71a4f6f90ba0eec1dc8e0b1316284c4e985e5068a20743a8874b15722aec61e88b71edd3e2e2b885ac9f0b2aec6d58abc9f0720c455e4f7f804e00a41784f7386d207841264f6f86ee210c6eb883f0c4e1e246434f678bb220727afc5670b5927662f689d89a0303fc2ec8d009e6717545a04e9f845e223c0024be1800a2f841174ce1911e2b025f0c88f11022b02117c22f17c233845728f49161d33865f0822f19c23f4a74bc78f0e3133865f0822f14b633841978b0f1f0a3dfc42e4ce1961e33847a48ae499c32c3c52d8ce11ea62c0a726c89b1fb52f861178be113ce267c5138a53066a3edc2f88e4d15ba3d7c1dd83b91e9539362bd83350be23eaa5f0c22f17c20cd47268f49149939365f08335045e3f3c19a8f9f066221741dc83bb1f492f861178be1138625ec5018f8b10ba2ffc33b8dd71e652f861178f4917c239347a98fa915b539367a48f6697c308bc5f0866b19c23dbc7d34ce18af63d9c7c14be18af63d9c42e46b38e8a338231ac6150c691a9659386ed163108be1178fe7162118d609785fc884b17f427b8602845f001474f822f1bf61acc2bd8005084a27ec51d89b314ba225454983410d4a3bfc57b8f730c691a966fd8a9314ba21741d886a51bf6) (ReplayFast.packedGroup 6 0x3a9c7b58e350eca0da26bec50707720eec6be8fcb1316274c5098f4a9afb141c617c0051126158c421860d185d1c86230872099eb001467a8d7c9ef30cd476e4cf599ea0edc1d888930bbe3de27cbc7bd0e7935f62838377000a1ac47cb8fff1426274c55f898b1dba2ae4421883f16fe39147368f8920721dec0ee903d187a35f280ac1dd16fd3f961658f689f2f00144498507076e0ec47bc8fe5108618347cb4ff9a0322a427f2c32d037a103a7cbc2cb06ee3da27c0c02f006616827bcd019150531e62ad8c789e1720c46b1860a913b17042a18c3e8a0f0edc0028507113a2a4c5608ecd8bd6410275bc5dd1751227675b889c97371d4438c489d913a22341db82cb1736086444690131e163b327b9c4350b2d3c2e446869d073e158437483ff103522761db82cb113a3ade2f5888d1d6e3b3674c8e0a9d6f22345ed83b705962ea45468827104a411c5478e5d8ad22e6244ec88d113a2e6e2ee85d115062ac456c8827175e209456d874b1d992276446869d2026410c806864d10a62d2440b816d0fd61ba2283c3b705960014283889d06e22e6c4fd8a3b13662a4c5608b2d066a0bac17681e1018a177c57380c90bd2174c0de83411bea2b5457b81210ace03a478885b10d0611b47264b9b876e0b2c5cd89b114722a4455f839f0ca215843cf85df15ca397458c8827104a2c0c6f88b269cbb2b944438827104a2c0c59385690ba637b46f486af0a8e2e643fd87451641392621a8d2a9c6f117c6954b9b910e0dc41db83bb05960cd472a8edd17560bac17681e11c6e3cb40648b9b157227ac4d28a2b145a0e741cf85e90ba606f46c584f10ac22b3457786e5190e19947b94b9b866a0b2c1b882ed1c6e032417581dd076e1e647848b9b1426274c55d85e90ba62abc559856708ea3d5c72e85b097370cd416583711e5a0bac44381dd0f323c241b888250e361c7c5cd8753086a00cc1cf84f11d4e392401e80370952275a753c09f01323e02724c2cb05da03245d58ef31ef2203437c86f5163d38de1b883351dba38dc2ef8ade9c6f0dc419a82cb05d607745d583bb0f323c2441388250bbe286c4ed8ae115b62b8c3d58e371a2319fc42c42198c9a194431e86d3132a08625cdc087010a1f5c688489d876e0ec444e8f96933b0af4769489d876e0ec444e899d157d22765cd83b71caa3cb419a82cb17560ec444e860d0daa18f47958eb7156a284c4e985691d4e20944068e4915793ade31e86d3110e10441628d8b2032261244ec3b70772395444e88870762214c3cc8c6a99eb177c5584b9b876e0ec42ef8fe48c6319ec5774507876e0ec400285070c6226c451c8b2d157e221c4ce839f0ca233d24cecb9b152118c61db83b106a218c44ce8a3d15262b04449804d837a0d042098283075a05dc0b986e90256158c026499d866a0dc476e83b7133a221c34e8ab9134a0e7475b81bd1b163b962b086e8933b213c4ce4eb7873e00b401789851d6b06f41a0812a933b1e64165833506e2209c412899d156a2af42b48eb4933b221c3cc869d06e20bac0ee871f00660e7c2b086df0dd219942018ff88c630cd41db83b10c623b747cb8887133a31ae55c901915152676443869d05960cd41d8879910a626742b48c6a9d6b203417586f303ba35f67848aba98d7221c3cc88530c1a0bac0ee8d2f0e3d18c61db83b11f2e0edc1dc83730c62227619a82cb0dfe07ac5d582ef204603242c0889d101a23ac47d86f10dd6415a318c8870d3a0d5c1b983750c6219946be8ab9134627ac4d28a2b1d6a209c6358b4915fa214c2b4867f0c1a3aa426786009afb0cd4443879910a61834412835706e60dd41d882cb175626742b4867f0c0220346be8a1313a63adc55e4d7d8cf619fc1658bab110e0dcc1ba83b907760ec46be87530e8a3b9426786f31de935f6443879910a635f46c582c508221b64402499d8c7a221c55a899d1b1606f416284108c630cd4443835706e60dd41d882cb17562164318860d0c7a3fcc57e87991e153fce2b485fc9e172ad44ce90148c63214c41388250f322bf458b89eb145615a43d884251d51141e1d880050a0e26c451c8b2d15ca2afc443864d0b3618c41cf8cf58ac230be0de86e88c63221c42986311691141e00283350a0e19946178ae7143a2654558888718d62d247858edd15be33d4427839f0ac21b7a785cae706e20dd41b9835519ea2b7c4c989db1436215c413882515b62b8c33f8ee91d5133d64438ab1132a28744c989db14360eec1d88825104e2b8c56d88530cfe362c16284110db220143a28e3715c130be1658c2f19ea0edc5498665066a0b2c17680c5205e2c1433d8eff15ed33d619a8ff2985f0edc1d883710cca3e5c443864d2026403434e86e3185e214a283c335059600142838a3b1436221c326882714463fcc19a82cb06e20d5c4298799145607ac67a4507866a0edc1d880050a0e3b747858ae7143a26545418ab115be221c3cc8825202a0e741cf8d8b0ac21ba436f83ff08060c8c5e088010e6a0ad42a387d6a02b221c4298d8b058a104436c8ff999de2002785c335076e0ec4165800506a23c2c7f98a931582224c0de834108260a0c1d6864f01c21ba43718edf205e04942ad80fb0d5d3fce3268f689e170edc1d88f970c9a3c2a7cbca93158227364499018936b0b14400450787620b2c1b889b5139a)) (q (ReplayFast.packedGroup 6 0xe141814e4b8f920ab439e4dff934a004c008800f135a1df46ff406380ce261403189b900260044007894b1c96425c4d250a98f6222da84bc0330062425c853c9a921331d1438e50978066004c008800f006208446598f1312cd392e0098011001e392c80950938a5a180a725c1eb06620b244bb80231ff20bac1bf9087190e392c848c3bf062a063442e50878f0e3b6c831c5011079392e19881eb05920bac1bf82ef06a2234c8318e4b20cb02b409a4e4b86623fe401182c905d60dfc4bb883d0f0e22bc46382ef12de392c4d09065019e02ac7268ed89c97392c832c5812101392e4bb8033005e004c0088023001e271406785df0162392c49f86390b31418e19881eb05920bac0098011001e20ec83d86ed1066259a809c82912f13c66019802f210d22fe1c188a31219019e4c280631312019c78c89b900260044007896d12f242744af8331202622fc4d081bd0022003c009909d12be0cc41db82d112ee25bc017802d00460c5418980e92122048c4c885d312962664104820d0ace03bc076906310c216b4298846d1675418e0098011001e19ec82e48bf876e25dc4b78023183a373442d8bff117d404e008800f002642744af89b920262f844d05013801e004c00889c50bbe404a78cc0631372261400780110026019c4bc90651342425c33588851e320d3484985ed0bca26444ca90631031425e00780110026019c82e8978a12700bc016800f069a3a84095812703620422832c989076e0b442f58011001e004c44288170e96254484b894a8beb0d347f240679312018c4c280670bea26048329093136141964c280630bea26044dc9099076e0b444bb896f10b637ec5ff8315062637440c6808111ee0b441db8fdd005e004c008800f00620c0c1b8894b107e0d8c104903f049917d635889b920ca0ddc1db82d112ee25bc011883f10863f7442d8dfb17fe17d4736850521432fec7d64fe5805e00b47f25065805e00b4196833113620a5e2f58fe480cf26240098011001e26848328063137226244c283b705a225dc4b7802f004600c41808303065a0dc44208fcf1fba0d8c6e78bff0626189c6438297116d018e033886d00c5427e18083e906052ece20d84d480c721f4017803100c62604032c3470601018e417898900260044007882312f24284417806500c6208c16e83ad00ce1a5c34c8095037a045e161841080cf045c0098011001e019c200c82312f1019e20089a1107221f443883d107a602540318067105a06f484f8bb2a14b0d345bb440190fa21c41e489890022003c009840120cb41944af4f638ce63d8a851c0ef0b5d42864d09065802600440078f49108627143068d32880300bc0188301060610041f488709c27228c4868380880300bc018830108020c0a08bc0130022003c411882f105a25e44c481171342384c4fc90651329424e01780312125419601780311e9226040a6c86f0605045e4168063001e20bc0a6886910c6208c83283d300ce06d40d28117213f19842ef8d74822f1b9437181170fce104a84bc211212e0c4a84ec02f0062426e1cd8302a1330cb41989094a12f0cb419790958d522602849c349060137361dd8dcca12300bc01681bd0bd2048a27ec4fb09fa3332847c16102ba331a846c5d70b7d422e1bb883ea1130ef46e8885aa0ff3c8c42c885d12ee25bc01188570542352c83f86b6a10f190c2cf5085a10220f2841c7bd1e9d420640687010b0941fe0c08b52997f07ac65f507d8f8e1cf283dc1eb0e1541e60cf8120a0cb1f3483250778ba241d64488c0ca0e71cec838c7410f920892837c0fd037d41b637786f1112d41ae41189b8a0d3004c008800f0e96254466d894a9f0f00bc0168f86a0cf04ac0938193037d418e66f9062a0cb1f2c04a50638e9626a2830c445087a2d3282fc60f034e1ada82ec827127d416e2e3859aa0b307b465f505784221bd418b80ed113d41461a58d46a09f01ac03487a6a09b0dc4181504788ee11e459d43a387420e8c03750438f1e1fea81ec2970396092a81cc70b203320241754fff89ea111a4b8ca29002e00544b84e4b901a17f430084290ec619fc27c8e4a969707945a54ff986fa1e2441f4fd38de20b344064f89867e0c8a7bfc03d16a23b3a7b5c34718953d2e43c8ea09d9f14bc0c78b389c9b0c5414e831699eb15c423685b0985f223c7674bef8b3616740bb8bee96e7389c5b945078e261c5428e404d8a0e001467a804d06a220e41d38893076e0ec46178a910bd2174c2ef81bd068237d42098283075a05dc0b9812101d23932796c01700320102726cae515ea159c56988930b5e16c4332846b08ea37a459087f90fce1cea71ac46d08e23932617cf4b066a210c73682cb06ee0bb47bf883f1caa1ac42f485d30bbe2b6450d89db158a3e2481e8fd2809b00141a88507107233d41d388930d3a0edc1d88c2f009a2a42617c50719ea3cb46178e349e5b00141a88507107233d41d38893076e0ec46178df51e5a3daa7f2c1bd02553dae1d38a83068206f4209812b050605cc1d64f2d90860ddc30683351fc930be1a88839185e0e9a6dbc67f187935f63a28db699eb141c0028cf51afa0edc1d88f2d1e9717a471a4d7d99ea0edc1d880051afa3cb655f88931ff135f62838d7d1c6b0cd41bb83b907760b2c72a8f2d108620fc7bf82ed0c3218ac2bf8583101a) (ReplayFast.packedGroup 6 0x214c4148657104a25044d289c505fa0bfc19589670ad208040ba89bf00de0b4428b87190e8a2e644a849cd8f32080417e49b991120e6c414840d134b208c19383e693430cc416482ea9333080418149958ce21ad24c8c445087a2d2a4c6cba308ee136626c842a931316c429785ae92972de44e4894a92ef083c79b872c92bf07a44a5c1e316991aa60f282cd05dd17d63ab8bae85f720a44a042958bce207a031c8911d6d003e031800f0682263204ac7db0dc900ce2f38816806311d4017c56f0cce16b2016c4930b89008e340885c8027041c19540118596431a007c5f5006626940098011001e025401189b9129620bc354898913ca257a011c0130022003c4a58095005a26342fa806300260044007899112820f0c017832312be081c01190cd134100be0178031070a0bea011c033134a25dc01181eb210e3fe46eb8235116623f415e82950526216a4c8c095006626942fa89e5212902560098011001e02544bc496f854e104a04ac02d131a208c86689a10022003c009898d213a018c4dc8e77064a03a407f899913023cc449f8f19138900b601989a5005e00b40098011001e264404a896f132a110c67a8999199a27344d085ef0c4625e409380e91e6241aa4e6c96f132a004c008800f19ea26644c6802f005a06f409080e9139a25e441189b9130241724e6c011001e004c4c68033134a26442fa86a912be159c69989cd13120b2c5bf908b0e0620324e6c06307862732699c033134a110c2b385890022003c009895f019233340af8371107e1e244a581eb1ec933d60318f8712de018c76f8033134a26444ca844300260044007898d00c60ec41e789b910ba33d44bc905d0cd6174c4d04cf58066004c008800f1bfe20c449f89b18ad226a630c858492df26a44b749ad881e1fdc20549a9a1c2018a4b7c6a9131a018c4d6896f01d2430c192496f931a26b44d080130022003c4cc86a912be26444b789b912da24fc78c89a912f126b62ef8fe4935320bc6ba8d3292df33d42bd85f5006626944bb896f00260044011800f130224fc78c89791ff226a47c085df134219c46eb85af1f723bdc451880b0ae6225c46481e51fe126a6007801100263c644bc8033134a183431c883d13421e1c338907e930315bc86d4095812a26440098011001e3d54008800f00261aa44af8033134a110c834497d83d634fc4048b7a812b263404a8b9f136102564be802f006226044c885f5006626944c680130022003c0f590dd21be110c22089c5012a2de438589a90dda438c4b38ff921ca1e444bc4095806626940f582dd1322018c0098011001e1dec87389ad0efa25e444490e913523f1c1928323040e088c11a82bb1bce104c0c980949f8f0b7403183c307960f341e78989012a26e43e390d91f8d43a601989a500c643a4103832307620f3c4dc90eb8f56216a873c00f0026004401989a51322110c4e2806321ca25448738323040e43a6612849f0471439e407806307860f2c1e683cf1312025471187c111264362872c06300261ef46a7873d040e08d415d90e11b19438e01989a500c625dc4b780130022008c007880710121bc437586ed05d60bbc4d4896702ba353c643846b112e02ac2d8802121c317347c350df806626940f580130022003c76d870d176a1dec37689a912ce1ef46a7873d08d6081c25182350a960aec3ff50dd88721bbc38650db8cf616ba86cc55b0ff5435e4538048a1a319ec42e4d758c1a210c4c4496d8ade199c2d745f58026004400785f5138a35d44b6832d0d524342861c3cf1cef018c1e189890022003c0098f9f12bd17d686189b10bea26e4031832d0022004c00789c110f21aa44af8033134a0c1c4a581eb105639dc4d686ed16f5404e43c881897c3188c66645f590aa00440078013065a430c4d886a912be00cc4d2894b03d627042fa89a117c2250480985f5134200cc4d290970c463ce44c850d5910a2062869c875103143464af833512f926061808980a187430c4be50cf8ace16c2866c5e91fc9060e0c0818310b9432e1a090c981fe3082862c0ff1813174c60450a78566089a747c2b5044d00ce01980311d1e429a789c341037a102a747c98d00260044007894b218a257c8648fb7006600c438f871d1e261dec3cc8753135a25e44c886f3107a20fc1bb872b0e5a1dbc1be837f08de11cc27b8e8ea19300440078013218a257c01980310e3e3c4c3bd8799135a25e43d5883f06ee26e4863c82f12814316031802f00620cec18050c3865a0cd484a50c18c1a20f2747c97712de008c4578c8711e224a481e877709aa227c1678e8e80c7018c4c650bf85aa15b440650bd8a46154a292c6bd0a4a154285dc20706313c4e01980311e2542e61c88302a16f186442050b58ad218642c350b3911a2f6a858c5cd0b3942be297872a9eef079c7bb50ad8d0611c42d64f6592ee25bc0118ccd0e1e3d9438650ab88ea320425186650a961b7a4c2c1930211019e42e8bff1181018e0098011001e019c8098011001e004c03189b1130a3d564e28d758bca35d24c2c063136226144d2803300621d4438e49858022003c009803100ce018c4d88deb12be261484b89911eaa25f22fac5eb0be93d5622182c912ee25bc011832f03d62dec69f8edb0de21bbc06580c91ea9425e1a685ed103f223c40f406380ce00bc01880631302))) (q (q (ReplayFast.packedGroup 6 0x1612662c0a3014201740958129017a039a2d4c87b0b51301606280e9024516a636980a7014a017c0308cc50b5228c43e28745100220ac3d345a9998a301434e85e9143216a43698a3d20563512602c6d3147a029c051860d180a1b926a2c0a5014e20043bd85671af228b43c78713146a2e642c38845018a0b941b88d44a0571a742f48a190b5211d43d486a70e5533162d4869d0bd2286405380a510061ea43e286a7198933c605380a50f8a33c2803c7471031400e84284489eb314cc7ac4fe983f60c0a7b9c7b710b51b4e44386d29c6b1d1441287d68da7208c41380a701461b4c372869d0106021c2e986ae8da718f43694ddb8c1e39ca054c0a9127934ee06a81209a3f231c0664d1786fe376c1794d038bf61d7c42c4cd5a00e1542641c9370aa130160428083010e188c30c8a290d1a39ca5d2c665190122ae05380a50ef61df468b45ab814a028c64145a994421a4c801452785920b2c6818a0c8933126451885ab0e8a149a2ccc2cd1fd1149e71a80e90932028c05080850106021c51688ab21d2217468f880b0a4e0c2450a812902460d1c0628d3a8a4f38d468f85a91016126451688ab21d22e9450c8cd5143a217442c82a1031602140418087141a30147e48f730a4e128c21a8599140a031469f4f73937a025c45d88cf1f41347e24c8a2d115643a45d28a191c6a217442c82a1031626f404b8085010625d404390ad0b5a2ce445d846d1a3e28346028fc91fa6281444f833503d602ac16782ee9a3f26f44ba80ed061a40aa602c499115643a471a885d076203a45e78a148b572e9450c8499146238d42d180870b5628b445590e919aa287442c87a90e7630142484cd581d2028c0508567088643d22d5cba5093228c42d590e910b21ea466a8a1d0ace36d42d64cd59ee2168c04384910e7516ae68f8a3d014e0294306883d0ef616ac66a88588b57347c51e8e350c1a20f43bd86d30ce216ac5148639143a3dcc74fc4350e31347e3cc8e3501d2347c0428083010e1c6438d843503ba43b47e490f9143a3a7c06282ef059620a450850f98146028487c50ed8e361c6421a80e9014602840fd90ed143a43e62b390f58b12031409150ed88ae24f406e8e9f8b363a7c3694d1f8146028468f4e35a1da287471a849921e943de0958129017a042287ac567010a020c04385af13023cc48748e7314521834455863d0b0a28f4627c435189e20f2876ce35014e029487a860d0da618e43218a29147a19c442c87a921da20f287ace35093228c48748ed70b6538d624c8a310e8a2e9424c80850106021c45590e90b6616bc4c08f11100e15cc7398a1d140a126445590e910ba38d42cb4d3f866a34fa71aca19145a26f404b8975086a1c340f18e351a992e9624c8a310e9a12645d288ab21d228b405380a501421324265846b086a16b440388590f521c24876c77b0ffd34ee69d8fc8a1d3029c05186650ce21b845144ba5893228c405380a10e922e9426484cb143a11ac21a8f738ace029c05185ad0cca19c451486e10c1a161268fc32d0251126605380a11a3e3dcc8738a19093228742b385ad08d61d4c26450e7937a025c4ba8475190216cc7f688070ae615c43da885d0e5e062c5f88a049ee728b47b990f10c1a350451490e91479126639185a30ea6126268fc6711452020c04280870cf639cc0518665014e1b8431c8a1d0ace18f451e860d0d061a144de809712ea161421a8d1f0b0e20f4420815d0a0609e45a88b390f6e1cc414e885a9ee743c45148671145a43c451490ed0dd63dcc3868d1b21cd43ce0c588baa1e3226434e50ef8aa21aea876c0850106021c50e85670b5a347c21a85850c46183c51e88271ce543a633889bd012e25d46a5883d19763d5c60e87890f0e1edc7b18b52a1cf2824872c0e30b35438e386880905dd2f961e1833b00d243840b3816d06de102c41982a517ca0bf2870c33b05fd27a640589e8a1bf29f45568d49154d436e19390a70649425618082fd02e64252866c2fd21870e341c7806ea13b0c0417e871b0e3a05cc28c9095851601ba740c2a10ce23cc42b3818b1d0216b283fc5cb0b2d41ae28d817700dd22f62ba88bc82cb182c41a819102ca051a834c7c70d22152282ec2a70ffd2d1e3358d310b0a11142218ff310ba3c8c35a818705422d1a721c6030bf6061c0ab8e42a053158c2ed86de9fe311ac23a8a850b8e16f2656c787195923fe1bb837d078223fc643454d9dee1ad435b854d02b62d4a7f2ca0d002e005400c89be9f8f158c44986e89f1700ac014870e9f0f1cf439d8481044201127c0d0bf05a6227a7b2c05b12ae1e2a7aac70320313cfe1648e569e5b2bc47fb8a9c9e4b12ec6154b7388323e2a007c00f16e50e8e00783a29e33003c8144f05801e3cb25f4c00f17d12fbe0078bee9d6f003c7924e77801e3c12710c00f1e7d38460078e208117003c0454089801e0222020c00f00810236007808c8087003c0214dff801e3842022c00f008927c600789f08caf003c32b4c35801e30d26c5c00f1b1537760078ddc9887003c6214b49801e2d221cfc00f073d12ce00784b296db003c5b6406f801e01ba6bac67b10b134ce0b4814699eb099c1464ba384fa097a4d2c34713492d2e0b68410939b208c41483e6937319ac6fd49a5801e24f4413893f11120e6c04480430082022c4dc82c5139a) (ReplayFast.packedGroup 6 0x1d443a28a39140a36a402e832d066a0ccc5048a0d01fe2d7438f81d521b501766d48499145a1d145188a05010a0174504871f03ba07ec1138b5d141a084411c8499145a36a438f81fb010e018430380e901f224f418b880905a21cbc508846b106620d427684328c0f36a405180a1194e1264516871f03f616a451480850106021c06280e301aa287449e8c7b0e5e11ac24f84330b8a16343038dda98f716a451488070de6161c51a8623104a28f25aec0ff067a0c9a02ecda916ba283416e8c7b093228b402f805d0e3e07fc00d80e70146028407f81210682285263dc5a318f63a125aec499145a36a42d18c7b059232d450e871f16ba167a65ac499145a1d145188a0504220b2418b8313031616a45148a15196a28f43118f49142220bc2d48a29147a31fc4de809712ea29041de8dd7108209e476c4cb59046222465a8a409b531264516877b0f3236a2711c7a90d4e1cb26d4cc7f147935363a88ba09a5303a47984c7f98fe28742d4910d1451346e24c8c2f145934363a88d5a998b017407380a30142020c6628d0d0241345633a8c3c99e309d4139823498ff31fc5188a050b5228a404b8085010625d4043883f107a189c31486131ce620b441a88311482284451a8cb306f21bcc3d5820f0e5621647bf885a98ff443c63f85a9145226f405280a3012e25d468a8a1119e220b44188a41146a388c41f883d1f9e37341b883790c4e28545a8833b08160ec442d8bff0f662ce2678c5a914520214041808719e134562d48a29010a020c043883519e336cc7394c7f907a021463f8a410106021c2d48a290c2632864168e72991b1d1439e4c7fa21e20f441f8083010a021c2d48a290c2639cc1b88a0d1b9e12645168745186628d463f8a0d1686353263fc8550b5228a441c8499145a26f405380a5012e25d43d487b3115a200c3ff8a09112a038c65083470e2e0c12496c88f1d7122ae43c8e8a893312645208c7f10ea22ac63f8499148202140418087191a3f244968a3119ba2812646c8ab0932290463f8d1518b228742f68a191af233c2455c499148232344558ca29a1b17640844cf1925a28c2674c1d7040133960628304994316a4514860d0c46287464dc0e30b3d31fe6468a39014a028c64d8a3d115631fc50a83471b52105263fca1509322904043808501063f2463f8a3d140a22ac24c8a4113ca328441f4cc98036039a455c499115629022d5c3850b55323624c8c8c9937126464d4ca194220dc42d54c89803e119a62ec2c9062d24b643a8cf083871bc40e1870a91bb1f1462e484787163282293c7b710b60a748834499942a021c0428083108e3f2424c892d1442149c50e8cc9147216a451489bd012e25d46448a0d0662373c50281eb05de032c0648581101a3d1446688dd01e606a47268c11167132264968a21108e33242d48a1510aa0d0407f8c211c462842293c52705923b84506492d943a021c0428083108e3f242d48a290ce2159c7888c1d10b22fdc496830d03160a8416590f4925b159c2d48a290ce226f404b8c1d10b2203437586ed1d01126604380850106211c7e48cc9147234a42d48a29010e021404188471f9212642e68a210ce2178c50c8f8f19d224b46448ce5141933a62d48a290ce226f404b897510160b3c1668c1d10b22fdc2d7889f054243ca672c5a9010e021404188471f92285442a80a5014628147cf81eb14220bac1e18d0c991324b404380850106211c7e48cc91472285468d82c9014a028c05089a105de0dc4062840b1a3a0482496c5a9145212642e68a210ce2332451c85e314323e3c2bd8087010a020c4238fc9142a26f404b89750682281450681eb05922684177815d1f3a033c46188c5112e082418983bd077e3e5224cc087010a020c4238fc9199228e450a80a3014212645108c7b19d2339450682c9125a2812423c083010a021c4238a3d0b5228a488186131ce620c44238a3d146a1df43768c890e15440e50a8847147a16a4514883d1082355c3c3878906e228d47919117065a0cec50691192206284288cc5a91452373c4de809712ea3f3c5a182d1190e374445b5117942a16a451480a501460214041808708160ec46a0885ca22b20d47394d418cd620c47394847942a0e6c42a8d411052211c5c94d419a82328450a510f942a34f64478e8a9993285469e8a1d19923a2a69ec5a91452443c5189115147a34f48864dc59b8a161288ad10f1462285444291138e9644461a68818a21f443c50a888f069a029405190e90825443e3758a15014e02943d4888f1002200c3bd875718fa2862886c6231079442e2f28fd0a213141427f86bca20f1bac3964d3d8e9634f2882c77d0dda327c385837103ba0bf2881c5a9145202140418087106620d451a8e732203184c6ab50ff864643f60ea8200a1f7029c052877b0efa1ffc3a28a2ca1f315bc44cc67b190116a644c85a8a1eb26f404b8c52a1db006c0a3469d8ef636a22d4c5a9143a177c34e45a98b52029c05180850106021c2b38569144231ec73985d30d121b822d4d0ed0c1a16a2878c85d0da7062c2d745a98da628f450a90f10bd228642d48a410ba6288405380a50146224c6f4866510ba32041d88a310822342c6d450ed8b52290450a86d3147a224c05380a5014620f4420877b06e2200420887a921d30ec442d502b8c5a21026a2c62b087e)) (q (ReplayFast.packedGroup 6 0xeaa7c0c28b05120c127b7c0df1e8b0d1c17f4ef58c46355a04ac7d901293bce02e80191f65290602e83270e82290439e4bcb8ba22f2a767c05d0c96193c0374ec780ba005c00a801912813a7e3388cbb0c46373c7ab87b70d6a352c420883d167213f413c8b509d03017422e8f7b0e321c746f9851b051201ba218c53d086213a273bc10506552d1e3078569168d30c60cc8c308fdf1b8c3f786e09cdf123c2ad90689cbf09e47b24e378c3220f271ac4430945388e24185bc9c331eac53a4e0385a22dc20f7c211042607ba700c1bd0dcd376e4788c869b8718042fd818920c90b0616088009b530b1420a4d6b85a220326a0c05d0ffa1fec16285611b160e7c4294d3b82060222284c5350a110c6e1db82d1063503d607a80889a7306d43714d2984f60b1a691c05d0d9a06ec6ee88009a3702e409a4d0b8ba216f2675c2230e793316342885d031616d265ec4750f5637ba65ac85d10b217ec150852d18ed329e3768e009943179c40fc34d103d31fe23a8dee98f7298c1688a6098672a8c0f58a46986303040a34c1780ba00547824bf19b862b7430c8afa9747119428e4b9381fa16fa5c3c05d002e006400a8978898f131c264851108cd29060cf8b64947b0ad40424a39820e16fa042c05d0109013616e804c845f0b741174a358eb6380a518c78120b1197602e816700dd196632c806b0cb928b62b78e5e945315a48024a2190123e0247fc37f11fd257e014895e932300a44c84a1d807a411a50cc0291de508be42a822e942b00ec5f84a118136348a506c9a71de928163cd8e36940310a4737493d8de632f2474c03d1d9d1a9e2e3900c8b57106c7ff41d184de07422d4c2ad1d8d12660eb8ba28153017400b801500322542053c05d1ad5029647480a08147121470b40a180ba005400c801713e1025e06b80c2810f017460b4085802e39da041cae716623cc457b406183fe1c7a02fcf6f05dd01760418a39142a0d3424c8a2d00ba28640418a390eaa2854042805f21aa28f202fc061093228b402e8a191a721d5402f8c7f0ef61c6c0ff801b1989021650a80831a3628e2041ca050b56025c51e85a9145231fc3bd80a1143a188c0438085010601847e48335093228b438d871903ba10d45bf8a110b0a15a488a40a180ba286424c8c311459025e2d58a15014e02946d488891009018602e8a19093228b403081fb0ea6025a030c06100ba286424c8a2d127a11443534061815228e40308a050666283419680a3014203dc69d40a980c20cb424c8a2d00ba28643aa8ceb144228545c380a880c31264516805d14321d4c030497585a20c5a42fc33b09db0f3c1914061942a017450c8499145a217c5108a011482018422e8451143a25d42b3893d068e07ec2764a0190be288441180a9815228f24baca1d144228542d48a29014602841a380d51a52048242fc499145a017450c8da90e3225d424c8a2d1b521c6c0fd805d14321c64228893d140a0214041808710be28341128a01146208445c98a41105a20ac4178e73146a28442b48b9d85a22e625c9ccb3146a20cc5088a09876e38ba500c05d173a286242fca1500ba286424c8a2d067604145008c2921b60ec452084871fc217143d4866510bd26f606282fe815331fc3bd805d143212645168719015225d622e8a1c8d4f36a424c8a2d00ba386450c45ab893228b402e8753143113b624c8a2d0e3a409c18040a9893228b42d48a2918fe188c3bd8e9f1999025e24c80971459017602e8a14812f36a438d405d89da282424c8a2d00ba31ec22b8c33147a31fc3bd85a914522e4c4de80a7014a025c042805f12ea21f440088050b56342c3d486a70f7e1c545088263146228d450287830f0a3f3c3958e231f6e321c2378207112e076c0544c7b8b5228a46198a3d1726017421a80850106021c50e86230b0a15a46504c3390462e4e2768a09186622244148b92986729042d48a29137a025c042808312ea021c51e8c7f186628d43c1878518f6216c42c86750cd639cc41a8a1119473f3c7544c7b98fe1ea43d590fb146130ce5208499145a30cc51885a9145231fc4de8097010a020c4ba808718f621643db88311ce6184c42086b704f2060c2a64c7b8b5228a40428083010e35024aec66b0d7f184c35a44ed89da28f44118da9147a126451680a7014a02140438889100238d440244ed814e029463f877b09da21f44008d0b0f521a9c5188a050e56388c23a821114422834303c3cf1dc113b62d48a2914820b740428083010e08bc508860705ba29042d4822f142231fc3bd8499145a029c05287ff0e8a28c427687ab106628d2276c5a914520214041808709d9181e3d484ed9a62445202ec05d00c312645168da90e31017624c8a2d00ba1d4451c405d893228b43a2805d144228c423a8499145a36a45028061141a0ccc276871f03ba08444de89750e5e1cc440388090de61bdc7ac8f370f76415c4ae40619b521264516805d144228c423a80850106021c03084ed1482181c7e4871f03ba328c5bf86be8c0f01745108a310b5228a424c8a2d1b5213b452080850106021c38f81fb044e20b473986671b5211d405380a51fda16cc3d480e91002219419544ed8b5228a433890e680c328145108499145a021419683351412285438f81fb044e16a45148323064e0f3c0748a410ce216ca02ec499145a) (ReplayFast.packedGroup 6 0xec4905871508be4864915922d0d1620c46c1522d9062024404983e72456006c049809107c60ec46c1855b11261b940b283f70a8220026c1cd83000a2a948758aa6a457024c048801b106208840ed906504c601a40a3860b245314f42a08cc2a417024441a8093105a0f9c1f183ed003e006c231806b0a16051c30590651a7a1d6265bcaf9164a32dc56b5209859631221f6c01f24120fb426e920aa44f1b7c1fd86e0a44b049c094816d01cd488e379872ca4432b8c3798ae0a43f401452943eda4121d441f6521d95c6486e6598ae0a43344ec90bc33b05f9485654e85671535484e00f801b0c16051c0358461241b12ec25885bc87db20d441692090e2a007c3a984610a22024400d806b028e01b46fa809307c60f9c1d888310c16098c332869b0d16151c0ed85ef23f60c841f682fd241948465988b29241f32cc591520d90ba360e0028d8287db0fb4094520b8ea611828e9d1d315bd482641a80910036007c233806b028e0ea41d88435105a20c4413860b240f1994902c85d23d5480e6b291fca4032c5c5778b15159a47fe23a893ca3fb1c3451a8a7503d629628fdc3f507e220028fcc3471a8d47de52f8b2b16622c7453d91f58efa41ea8f9cb2921d62c8a8f8c85b23ce47be51a8abca3db2c9c8758b20a3d7381459851e99aca216c38691e69f333e6459351e7962e1eac58a51d996622ba48ec8b12a3cb0b1c8f1c8951001478658d8b2314ba336c53c51df96622bdc3388b10a3ab475457751dd961619c45784d659aca2c5c3798b14a3b72be45898be115d147663118584a3af2bd43388b0ea3ab19c458451d38c462c228e8c6ed0e19473e1648312a39b20f45588623156d472e25b91c98a2211828d0c04100860cac1d8808b011a02248d0896921d21ea405080a921d6259c022804110ba19942e288310042434449f51a18112023404591a0a38f09e45a951c58332030408451c39646186457f4bfd8e962ff28e0c06b00da0eb2700c8931c0146fe1d983b5167146f610787af0e5946ee1059054a303224c0de85d3068e460420a82c3058a46ec37186e7176215846fa806f02ea04aa8ddc6950d2225a28c0c3470ba606f4449913b072e158477286e700ba1a5434889690586104c8c0880092d3005c4b44ee591263b928dcc3cb082546de3e087c3182d46d640082a51a5146ce66685850ad22baa8d8c06f2276450a8d7c37b108946b628b913a9763158c5d851ab85b220323e7c7cf183146a62e690e4a34f038c8584e93825e3a4a8d2c2b30449468e35186a10109453e3a48e809cef21c48a7832b22e24592436c6a30d4221b443480a104460cac73b85bb1c3946861e780a6a33f03fc8cec5d30b7d466e4698134a33303fc8cbc3410651388e2e48e22a32b167c0888596a323464473b83d910d645b43a14e2b803212247155193891a01128a7c107229d39de8c8832b1cee453c8c48040a3230f6c00951839bea048a8c0d1812305463e51e8740a31b1d0c3e387c9002d462e08383cd065545ee24783cd079645ea8c4c48d0e85461e1548800a30b195c42951838346151c15b8969802a00644b451818a8e068c15b8016a2ff04142e2517d879a021c19d83cb182e0c9a8bdc01722d945e6190874322ef1f1c3e48c16a2eb200c3fd8285058d45ce47288aea2e31a8c08387390b89454e3e29152a2df21f4207516d891a123c00a8044a2d7006400a8017004145a62e2848f0141459e43d8870a2cb088c75b85c4a2c7136c2a48511086542f625490bd09594586037845f0b2d457e39e8223014945761e79152a2b714dc2485159858e36328abc5df1d9e166a8aac1fb0601454e43e8870a2a3088c1ec8322a29f1f4c3ea8c16a29b0c0417f89dd0a0e44ea8a5cdf5025145260fe90950e3d38ae71585c4a28f3e043ff50a98f6642a2807c4fd201d45161a08c20a287037c17f51418bd22d7407f8edf1bda31d4043513f8c32180289ec7f70fd20a3289dc399072e01ba89cc5691d7944de103821116ba2a2a89ac0e100dd44ce2e585bca26317843ab8d5aa25f09fc131512d8c9e377275dc73d1d761d02895caf9101e216c5a183b1150a0c8c19d9129949e013453551278fc61c6a12dc25b002d44963fa86e2a2470e241c3806ea2430b245cc43958e9202921c9c395072601ba88fc4cf16a5447617e8cf70605446e1e18322a0d711d433d8ac898ef216c5ff8c7680bb0174835509580ba4252866c05d2199427602e909c801f017400743a380ba0e8a78cc05d1e313c1602e8f0497d301745f44bef80ba2fba75bc05d1d6d388602e8e209c230174708401780ba005a00ac05d0029006602e80189c570174715465780ba195a61ac05d1869362e02e8d8a9bbb01746ee4c1f80ba307a621c05d18852d2602e8b48873f01741cf44b380ba12ca5bac05d16e92db602e8b6c96cb01745b2406f80ba01ba88cc2791c25445e2b3880ca22b07b45bc827905d5364e3a68d92a21f017404280150032005c022873ea2071f1446e873b090a021a87dc6eb0e1143d64f989eb0f1e1de2879c05d0c8a190403750e782de351a86ac33d1f67038c7d950c39046209c5834ccf8dda333a834c28906053ed602e80191f6941962a18547198541663be8d78a08f3274813c809062d4016544821116153ffe02e90c29f6701746a38301001e3e7e1438f9582ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0xadc154808b251a199467d923d0d8e035c2cd4cfba27633ea946d27b07ce024c6b183b122f2164c84f85df1b0514d6416860923e6117c921927b0e2a0ec41e585350cca003c42e8aad12d21a2c002400f8676003c17e528387de0a3229ac82d0c121d148f9924324f61c541d892831b06177c29a528ba1d62a941658377207e422a92dc76106c547ce304875123e549265948a931646352452e51f3905a496c9218609076247cc92486650e8a217491b523da47a00146b48a62a49320b493d925b07ce490c304871524924a261a382fca3e749ec1f380931ac61c541d8860b2456427c3a28d630c1604b4624d23710b638646b490df189247ca86fcaa521be291a91bcaad152a0b4491b525b8c121c54921882d25120fb494583cb0ea61d14113927b07960ec46c1868b0032472492d528ba2fa0cec17e85470a720fac1f78800a513490c1e5882d24f6182438a83b125061d143a98d83112637a4288855b00321182943c50b085e1182942cc310c154a0e90c833b0a160c04915860aa50326d40374f2d950a3cb45275271a2760c0a921d24324e149f606c80c2a4e349c493dc0911ac648ba938c82d0c120fb41d883e301260adc1598d630c1649ec00e80c124fa49c43a1927fa4ce2b0a93ec5c509621d14249527b87c60acc15b808b085a1d0c56183b124cd49e6091831d025549de07f85c4975b2eb44c35267957a43ac55d50f5807a43d449e89eea44f024c1ee4609906a18228f8c7ab10c1182641386089e1730cc53145359e1645e46b18535244d45e693c860a8c13499c304917911263a2c8f84e199c3229ca8f8cf0b105a49dc1f38093056e0acc8f8917905521a249338893100212e49328758a4f348ac2cd5277a2f2499c4168f0b07620f2c93b86650d1621744b452778c12499c8bc80630796224c78590291f521d6444992770dca05941fb80150f8e48e293bc7e10ab60282930c33b13b945e6933882d0c123c2c1f6917907ce024c15b82a923e22ccc400888f24ee164c93052779e160f9c04986ad05660adc93b859b0eb212c42278b8f017a022a93bc59b0e8610b402280dd24bd45e6933882d0c120fb41d88435240e45e493ac88f0bca2ea28bccf0b076210d48bc91eb24ea49dc2cd84bb23d23ea41a081dd0c1604b442d885d060247743d58aa71652482453a5277a456182c6b1842f1f52023406e9254a4eb3c2c21a874d1f52182c915834113ba00145538aa314c630cc8e85179879645e493984bb0eb149ce2df85bd182e04142448044a2f345b48bc85c4a4e312c4931526f8dda2a9a936d203157149ae55e92698f562aea933cf0b105a0f8c8f892438762490a363c6c50d8e2002932c74d24c947be56091ef15713c2e0488f0aa3e3024c6b191f10c1549963a19263885a12428f8c609011e48ac2cd84bb05520acc15b8093105a47c493085dd24721444231842d0e861d62930cb33100247ec1f782ff24bf00145538aa31556291c5318cbf8efa32fa8f8c609011e48ac2cd84bb05520acc15b8093105a0ec421a92570b8e47dc92f842d23e1497e049849123e31d0c8f891f2a4bb2ca43d58b22a4af2ccc400881111292cce25c85110ac9080e101828c8c1320d4304481396662afa304c8271026493c91f83a907da495c0cd89f5097618240cd922b105a0f8c1f383b10e9a429c92d85490fbe1b7c92a833b2299496e60b87d723f60c9a92bc3a924ae182a92cc2cb222d495e41683b1086a481a92ac82d0e9a360a929c889100148ae05f922aa3ef20b45614813a3ee209c15b882d0552493c1f68757100211a4447888d102601b4920820105fa49460028a96a48f2c745748ad716622c947038d78a3ef48fc15982b70e860aa492783b1248e47dc91c882d1b0547de21a882d104e35948fb885b23ce480c56049f588ca11a400e89f4a49f12e42888468a48f20b492383df247e0acc15b8743104e493621a83b12492359415b8759097247ec8f582fd2476492e0ee870ca4930aa415b913b07de14444005247856e209c154808f07520fb41d883cb248e01ac03692412492490c3055249828e02fc4cc5247904e20b41d4846708d2007425d84b910022254921924582ca1b82921c82d186e2b0a920c06b00da0eaa91fc4b1085a11921f6c83507d9219e0fb828c87db0fb47858017055e021c433871503b548f642e9236a46b16dc2484f0b8346066c785486790620acc15781db10ce20b421a9234a4171c3458e4867856e219c2588e1c90cf0fb46b1882d056e023c433801f0036118c035806d0a22482c0a3860b1c3a1244344874b104e0aa415b8801040a22541f791f890cf20d4433523b962a48c68758b1690cf0fb4918875310cd48de52f8b2f14f60cd452f8b2516b22a52433c3ed246212e4258801f086a119c1d4922f00d6482c4188867246e005a91cc893100148de15b8e1d246b0ec491a51eda3da2cba91ac1dd2467359438691e91639219e00d81470c16005c15482b710ce2002918c01f08ca118438a850b2417482c917c1a30336182a905c017010e0abc0ed506587b60f6400b43ed906a0fb4416920b097612c422c88310122024c1f383e30762024400d859b24564194916922f0d16360a917c59b245a360c4499028a45b486407281f700dd419666190650a82182a915c167028d482e0488835012620b41f383e307da) (ReplayFast.packedGroup 6 0xc9274fc82d04ca12e400784351d3e4872932cad51646314457b521d8cca26148f54f058f920b0c91c4e9f8d121a2c34787591d3e0054782808506553a7e3e4822324c912e641682650cca003c21a84b9097612c43a68e9f0a6a47aa7d4c33314b13a7e302843516aa47ac92f90e5067a0c9419180f7040e010c90e831f018a16242b38aef15ee28d45794cf790b22af455c87ab146a2c8a29ad26d0a6a21724f0cd651d4e217442c91e70e1a1c24014827724ba28d44f98aa715e62c7c5868f571a963aa225cc43523d6199425c8985a40a21ce29a87f795560edc549453588ce0edc3fb44b988ca12e42c9925f067a490c19181d513b912e63028cf6875304ac4f08985024d0996132882d086a0ea428b8f2510e6165494b903308c616f43a691eb1aca497c89d927105fe077419d870d23aa14d21d4c265105a003c1d48893252612ec25c86de87530ea474f84bb19ed3a7e1d48fa908c6182c0358c311d3d49b65558b2316522a4c8f7c7ab16853a7e7d48df519ee164c92f834713c2059409047f78fee2a8a233c467151533de872925e8fef329c5534467951e38946fe43a9886a119c23283a900d61d34906860b186247ac92f8bcf24921fdc01489a323a226aa3fbc7f7146a28ac4f58a8b162a2b7c5778e9f16111fde51989f3151e2bcc5718b1f1d3e2c32132c00f19ee4a5c21a91ef254212ec25884b90e9a1b8436f8ac10fbe1fdc13290e524d9099623383a900da182c0b285490322006c00a822904ca0ae2950d29725273ea423184650a22177c30586e1032245e28f7c43525261d348f7529f94ae2a940268a72a5273ea4231860b00d61444618832b0eb2365439b87350446010c2a48145002933de416929f19ee12ec3a68ac124be4a4c94ac60d251d4a4e872929499ef4a4c94f882d08c61194035806d0a22145c9208fa90c1610d48fb925f0eb233dc2c9830303ba08040ea801b028e024493292a1247d33de92f91790b36023c67b91e505fa48fc0ee92a19c162af48e88aa2a52720b494f91f7001e4a8425d874d24be4a4c306928f15814a4e872843508ce0ea4035860b18620cac103929316362c8c59487ab220d4a860078fa908c61d64035806d0a22145c3058c3106561cd411191e4a53f48347d4846308ca01ac28b860b186217342df529d95522a441db91eca53707ac53c52998586200294bc63910e54a5621a9293957a28d4948cadf15de474c666528f9572355c55e528d8d161522919c75124650abe15782a905194a0e545833114e149ee579867116193c7678e8aee801f20d4007523d999a2aca91bc19f182d003e418800e9e4b163c79251879552210c53b4cf586662d624a8c0051559003e8c3800e87eb18fc03743ed95ce159c57b43e9867a0bf2007c00f07da209c41683e908ae10b438a85170c1a0ec421a87450ea248f44a883df19ea0fd47fbc5d30b790fd68f692371c760fd47fb884324f3298470c8b4299eb44ec9444951876248f431f806f003e183493c90c507ea2544420837123d20b141e58cf4a4f3431419e82fd24a721bc4a8523d8cc6495484fc17502ee0c0a6c1c0912479003e41683ed24a616541f486390e2a0ec43a29255001e427c1ef400f876218e492a8517001e360a92ac005154e2a948758aac9b0718e42ca83b11b06190c903c60d06060dc4903525387d20fb4926c7531855492e00283f5953648542c243f387e60fd43735243867a0c021f4c83107d1066e0cf819b018602228f4c37714c93fde5558a9316463fdc52e51e3a2760bfa1f4c3e9230f18141f646c7856e461a1f4d1e30eae478c8f483ed0a2e1b1c2c7882d0c8643cc31c860d08c6007c133874b214e490c162888f103630341f48202a4870f8c1ef819f170a00145538aa31aae2aaa8f1c6c723c612e441683ed0a2e10d4321863923d243cc2ca874d2486497c89d924b07ce02443eb91fb05fd492e28b83b124aa44ec8705243a48647aa8f1c82d07da145c81986c7086a190c31c91e921e616547d48463003e478c599809107c60f9c930925ea3c7099c8f5924323d60ec4162923f23c615240508743079a0892921c3b1112a48fc400828105060c0c92f523f8f52216a8f4c3ed0a2e40cc36386450b1e20b432190f30b2a18e421a8093011e0adc15982af05522ccc91f844f0e86478c8f4888f136947a61ef81bf1bea49e28f1c3b123d6478c8f489b503ba4a0a91fc3ed0d8e18e40498b330a2e20b48798643086a118c3ab82af056e48fc1ef92430e9a3592921d1eb07621d344da923b07de492c89e523f85520adc1e591e2a47b024c1f352338eae118a903c84115811b1e41386c6a3e722147504cfb858a494a363c3b1086a20b4903843507da145c1d4923f249e21cc23484bb097a1b1c2de882d0c1a25441d8874d19f61ea441e885b1c0d33ee2a48019032a067c41e8cfb23f604a267dce070762216c55e877d23cd1b1e1f6851708d21d5c1f6851708d212ec91f85bd086a1834363895195ce333457b46c787da145c15b923f05661d0c15482af08d210d4927882d076220043638893249a4952363c60d246622540ee863f00de21bc14643ed90620fb2304cfff060514d63868aa3151637ec58e43ed906a0fb2010c9c50042259466f895087db209c30487510c1247cc22f8457105a490c93d871507da0ec43a2853507ce)) (q (ReplayFast.packedGroup 6 0x190c926414d84ca1d1441680211e4a145c1328715086a1d4c61585950c1a43cc31c814d240e49c40028951154a20c43028c93154d48f6235893ca40f18349038f63800a3024555414d84d23a9c0a69271000a25444c389cf15322aac5508aa5153a210465d8c1d0ce21edc7b1854c829b2b040a68c08a3cb48f45584c09908208768f48a96812f03ec60b4021904e20b41328831012e1d4c3a2821d0042302497691a923b3001486f51b5a3520012604ccb7181244ae94e8ff1a1be46d48bf87ab19662d0c42c92df243d302665b929d196e3e3486f924918122c7c5468a73076e4a2a604d17f127a43ac3d583b725a62a043328ff08043087413287450ea6025c418882d0e2a008489582a522564a1c230806b1812144403691a10cca182c61885c50926151404991e521be4bac00251a1a56e36ac8bfcaa714b24a9c547512b886a4a1c230806b1812387e8ec895098131a243058c31181100861328753043a20b43a28831086a32dc152802123424bec8ee92f521be32cc103912a804320c41328745105a08743a984610a22025c01092f9196e437c705927e854b2c9c52d8b211a922a42131c6651bd10086416883104ca1d4c3a2821d196e1184288809704c6224c6f486650d160082131c461250e1c5492092e8843b20b413287450ea6025c418800f060e087470f92ed04c6001492a89cf141e2a9c5238aa1154a2ab43d586f310b2063c33a91bd18a5098e416883104ca1d4c3a2821d001e1c5404b8e1f25da117c90c8ac308be1c5490c8745157a2aec22f871524321eac49e8cb310b211ac10386650b7a17148bf859300824ac40ed82630562024c15292569c3f387c3328689242600144a89269954e36ac5525213867a3b7a8eccb3115d22c4c311858d25c6210270fc46100d64a1c909860b1862171419584930126089a10ec82d04ca1d143a9809710621c540078e1f08be08748d09219000a2a9c54c8aa1154a2ab454e84750ce21eac7f651a195862af493492a4843b1d147c691d925ee10d43a987450be23e348ec8307043a224c358857b1d4e46844a4885d253f177c0de86650dc5252694f89158f561bcc49e8cb310b200f414e852f031e22c44a489150d0e0f046288a4b009a299a8d0cea713562a9c5948af3163e29645688a751caa0cd423a908b1086128c27f92d0843b0e9c38a85df0b36038406b8e1123424bf410e81d9010a44f42ad868b0dbd4bf6191810f065547665568b2f1662297c53d837705960cd480fd01f05d93e362ef90e49c3f20b413287450ea620c40078435250e11840358e1f23b24bec33291dd0c1630c47c692f4a5f7216497a87ab16462bc45708be116154bd65948af3161a2f845714e1f84ca1d4c2308511250e20b43a2809710621c540078e1f25ea4be64498de90cca1a2c01092f2a5ef2aa48f6ca5b23da013453b402180420b0c67792388043005c00a8020a5eb4bcc230806b250e4bd43328f84a5eb182c6188abd15763e363d586f31f1a1cb2979caad16562c947a08a7b25e30b2c5cc4e1fa48648ac305868b25e20cec90e82c3247228f470f80bd06514bc692083e8a5df150c24952ed8d12171c8bc8d630a7a16f2975d2870c1648ac03252e99c1a1994950860aa5c70dc40628302a1eb2a9c6598aa48feb199430540c18182010204bc831105a099438a80911ac64b743a9874509262f1c971845f0fea025c87a90df000a491689d91f8a25744ac8dad1dd256d44ae65987ab243e2164338912a996f2c9452f8a95042232da87ac68f112606d49744097811e09943a2882d106202446b192dd0ea6124c5e3871525c61fd411587d721ea182c3478b33112a46d40ed8097011143d6047822b025a051404481db225e44746248ac31c16437a3facded011e1d140488d6325ba003c19582270036076410387d70ea605ec37f84350fea2ccc8f28269196e3a9c87a8abd254a32cc85489a716462b3c58591dd1f711fd63478165248a1fd4974c5df0dc5491634785df248932de5958b250de632da971c0911ac64b742498bc7011e10d4230806d0a22098c971822b03b602240a2860b0cca1a3c8ec90df1bf6216495b87ab151d4b8e6f692e2a5cf2aac5508623153547667a091d8a5cb224c96c52e3811e01b413180910fae4794347860b028a02240ed8ac3040e4b8655e8cb315754b760d092dca5bf19c454251d7a3ae2cba96ec1990c153d067a08ae8a5b31a3c96c860aa5b71b3420852d983221b9296bc0e122ad4a9e1688333254d4b56550867115394b4e42c8b2515f22b5c23a8feca5a339b47d652cf86d20d9414c824ca59b1efc43852cb975625fa6e9c1691ba54b2623a8c9ca58f2a046408a8ca58b2b8456c8c8115892d2e0b98b4aa58739e451352c195da188c56c52bf8b12057c2c24e1d85a22a424f8c0a11c3a27c295ec0ed143902f605e8040a577188c58552b995462d0c54552b7954a37ec54652b5828a0222959d08b14dd4ac60fb81db04fe0c0a132c83104c94abe1a3840ca55b00145518f0b176a2a92955c37706d14aa62e080bd1bfd4a9e1db8b58a54b2b0c951cab319762ada950d22b060535a657b8b2319022b5263dcd6918f54a4e1088a909d3f0c941918041043a305a132c82704c912e61db8a8284cb20b413284b91d3e12ec3a68435252e47ac3328cf724db06f47e3521d982e) (ReplayFast.packedGroup 6 0x47c3068517028e11a490691e50976493c700400f904e003a4face0b15850d9e6f6921c801f20b44188021106a493438a8147023e003c21a860d13ea479400f851706ce18fc0379253058a224c208828d0db2099c15889b493eb10b42de85d306cf145c1b3909f0cc527865278af115e62a1440ac2112445181636c84108b7329341088a828a6b33345714465a4461cc423a8ad0885f156c9464021905a008408f86390c8616540a385170c1a1d449199033003e44cc41888351a7a47dc7b189dd067e4b42010c82d00410596379872e8043047c2c781470a2e00840b290330b79008608f86390c86183421a8165106220d48f58021089e4b7c41e92010f0e1df493d89e082cb115c232414d9aae29d20a3c605023f003c232811f1062209c2dc842f105a007c41a860b003a059421684350ea21d5c3a5814713ea11a4927808f25ba01b41138bc704020cac40a85352482053492845358ea21d5c3a58cb7111e31241a48301018a14d49244c49a3820d342074815911a4b620a3c74b085e20b400f8835003a05942169133189234f48fb8147011e4b74113832b25a1051e3a58751105a182c0a3922b1a6645e40348999102a4b8a624c5dd13092fb63a78df496af2a243118a8296674a5c58646ad8d5a37f453a46ad9bfa3b6c52c45b9904e047c0078465003e10bc4188b33106a16e43a58665105a1ab25aac00515551ab67c28ac28b731d2c3ab8751086a223c5ab924f105a312440a8b55064a0c8c96e85b9044e024c3564b55902a491c9248b55229a03142ec8535997a4a7429a8a3517da2bca65ecaa7146a2a8a5aac66516a931269238ba9181a49240028aa715322a94551905915352d5e5ab85e5105a206c1a4895096af179442a881b17520d244188005154e2a945238d4914f92d566b2885923fa479a599c831023e20b43a58689111a1d5c3328b330d922d540de931696ab4ac42cd4b33911a1d443328b33249e17ac3744b33911a3a2c8fb874b1f0914d665e8ae288a7293c5788d491509113656f911715dd047e2328453104e20b44188835001e10d408f85350ea61134227920d0e9a47ac6b292ad252221cc82881dd23ae48647f84535885e209c416801f106220d4305801d02ca10b421a8b551bea14d404892dd16662f1c92f8873068e45345ab81288a6b051c03482010a6a497a5aac42f104e20b400f8831106a182c216801d0e2a115c3a283670a6a023c96e8227178e0cac8958cb68a6b34cc9504367885a10d400292e723b249dc925411f88ca0074217845302ca261425d845308ca00742178165130a209c1b3801f106220d421a853516aa3124234806d2482080408f8ab926022af2624c5df13092d564c292e50bbe493a4c2d1250dc125263be8aa68a6b182c41a922b028e27d4034915686cf1194229842d1fee10d40078465003a007c217842d08a620c441a871508a2115c22a8745130a20b4413860b025a05942f88cf7011e04f496e8267044e01bc1958cb7249214d44a48371107e437c70583671b2e36643b08a8e92930a3489e8b548a6b32dc35885352276312442b8ea721be2d0c4a48a8e99ef34cc91593130a6a0c0c93f8aaf157a49ac55d8cfd22522a724c2c82d02ca3fdc4c24b558ff21b924c2c5f1262e1ac49798535a5ee224c3fc841088a7209c418882d106a199423284351c3e2614229874d19ee10d441688311c3e1d34956844f089a1994216905116aa47ac3328534a0a335948f585352522077490c4453930a119441a882d1062387c0078453086a21ce55c8ac1194e2af2229c435106220b48f58665085a114c3ac90510d361a7c00c87c90e86088c439520586662a0a439c87310b941468f5925f240a21cc828833b179e03a497a910501062c42229c831105a114c8d0d24524bd26162328835105a20c470f8665086a261425d874d24da33de67b91f6930b119441688351062387c3478831105a10b421a8759130a47aa70fc665001e10d438a845108ae11543a293151c3e3e148d08aa9164e2c8452d80051966486494951a1a34248640029268a62b19943449315262f3e1456b8af9164a3d046405315837a1a3c34486b10cca17c498a92f3a2764bcc42c8ea710ba4c344a487ab076e2a924c2c6650d1600643e48e8913094c56449868b08220b0c00c531386064bca988ca6903d62932986d30d15a14c3e3dc89591f7132f656c8ac5197a2b82986cae3163e337c579530b94fe0ccc52453098a72151c400530794ae1eac52c53058ace2e6294cc7cd10fa4a62981c8570e614c068e88dfd0efa4a6a97fcb27162e29d452c8a8f03d6268297dc5430a8e1d0a97cc25503b54a6e94d8a5ca5ef224c6f452c7a58e2a12232c83508c94bb61c291f8a5d72ae4974c77d1579047e181811f05f94b7e5988b2315ee2ca48ff8ad4a52f188c57152918e1a41469488b1a88cb209c94b802108ca20b482892dea5c720c456192d1000a0c8c5528aa7040e32ca96fcd3d24a137de0498df6a0a348cc82892d3911e0d247d75051a4824142968d2a5157a38343d591dca577088c1915297804211942ee902f249a4a5c919888d0a221ba4958c11b10354a76545923b876e48ea942ca4319ce298292bd2850b7d49562f5907488cb0084926875708c949363a88020a40f4b0457b4265a5762c8a0a6c34b05f900861328021029a))) (q (q (ReplayFast.packedGroup 6 0x1d641ac8465162e29d452c833513ca20d455351499242111a877c6650ce22c3444990c58c7240a272dc93921dd16ae42c91490e5511966b284651cb60c1c2bd8d65093617c43d590c523fa333c5dd8d57193e2d9c280827502c216ac48d89211252016c03a8bb2a29311ac3328ba4a18b1eac51589eb14aa29c442c893d237a3126875852f031e013462943599aca0d6451989f313562c5c58f8a7514b22b8c19a907b03d61dec3c4878723fa27944bb843d18922c348028af3222e0b341678d17169940162f885a3200a1ea476c4c498c46375c79588b3115e23dc44f824f1891401644985630b9e1a244da83f50dbd3b6642c872b1f6e216c297818f018e23021accd6506b2119652b8a7323ea2c521acce5b060e35943d5883508ca0d6476c44658f56359423283598efa47f46678d57193e1dc49888f0b06b215f45cc446594e2119455188930ac6173c344903b0dbd3b663d589a3145629545388adf15de445c2b38859059e2fdc3428cb3127a11dc50a44658f56268c52a8b0923a6216433b91bd08ca43aa72dc83524952eae52a8ce715151fd63fa8ac0974b17242de47f5817a1fd48f48ab914923de453247f5817a2af441a8ab91e16333a232c83d1082355c3c18a2b11fe29c2152c0e9179d02f605e875314be20c44138b31165e17c46c092511cb60a9453d8ac306762eac86280bd24a217c46c08b2f104e2cc452f82a514f620c43a98e5b15860cec57484651626188c41e88410ef60dc438f82ff03f6031486d8cc701fe2be2232c0bd165e1d4c56b92510be236044138b3114be0a9453d88311cb62b0c19d8bab164a43d41fa918115f23d0417bcba525ed0a9619a8b5e817b20c405e883515521d4c15291ed157e0cec5908b270f56216c1d88464817b1d4c05e8827106a20c492882f7200a0cec5d587f524ba3b64862d0f319353b66418883524a202f43a982f7104e401419d8bab0fea4a4c8628a2f13de269c5678b1f15c21ecc3d88ed91616224c1fa90f5229221749198841107e18b431587851d5145261318b0aa1eb224c19d85610ff2156c89d917d081943164188835104e401419d8bab0fea4a4c3d587b7146627cc4d58ae31db22c3487a90c526193b66311910d1f9e373442083791db143d6332883115c62b4419d889307ea43145798de92252156c0748c31a2fa0c925d5c06d229124562b0806e8feb20c441a8827200a0cec42d83b108ca2c8c42d8831106a0ec4191820721ea119458f8edf248911961918207106232cc2328edf15e50bde4138835106217c45d58a3b16462ca45558a5d16aa4a9c48a40bda516209c41a883124a21d4c80280bd0e3e1e7461a914d24d502f60fe81fb106a20c493590f3229a167c03782f721b630c405e84df0fea3e12935c83124d64a42949caa50f562a9a948c8312522292455d89d31426262c55e8ab1155e1bcc8de8fb7127a216c7c2846f11d23cbc8d5889aa52320d454b5005a00a4922945c827106a20c43a98bab158149fe6cb8a96a4f703dc0204da38dea1caa5afd08b16fe1dec5af4d2788ea349c6d1527781122704045833b24394536072914ca4a7229449c9252a4db2d7c5bf526986ee0b2c1b1525f9176415e37b90569f7b083c7de5253895212ac27d85529cb72c945958a5f165e27fc51f8cb7152a168c168833304222d641da83b31732488c18b87ad016e396a927c6391f193a8e1bc837b06aa3a8c754523395760dec1bc89a713de28bc1d883bb10ae3aa477b8b0b112648ca922caf110b6216455d83b107720eec8ee8683112648cc420883f0c1a14143c28a0d0c5a3e34570523386e20de41bd82fd081e28340fe81bb09e201ba8bfca47066629f2802d0df249e45fc58f8a8d05a20ccc1db8313200a40fc41f5005963e2a345a189ef145e0b449278333212242a41db8fdd134e0dec9228c87246618ac306862715c23e34802517fa2fe35243d5893d196643ac4c18a0b150233f4239846f07762a1450a82d9173215b48d385b8a4a31c44007524f94ae29648f78a44a48b28bc4f789a7163e2a343c182d121222d0c8548c86a14314147d64bab8be2492c1838bab140e298c53a8a73000a245635889149757492c18385f1249e0014421908b0d6214149228bab1406245452c4bab86ee0b2c0268e55066a43ac42d885d17fe2eac7368a3313e64282927ca99154a2a9c3d5893d10b233f4235866524ee2a72925d0df2496493653a8a7314c23524521524ba496491652b9245163d492e8bf87ab25162d0c0268a44a48b01349455233907a49228fbcac50c462b2a8f5c7cd05860ae28f2cad508ea2bda8ecc7cb100146863e58870a32f1554400517990ba4774875927aa29b43cc2cf44bf8dca12fc371512b868e46c27dac0151f6944a62b388d487eb18ec1fa51258ba6380282cc019182e00b2828c3c3232d3fc61e281169ec718e42cb4e1fa2322102699c37d108133de3db88b68c1307f43044cbd83c2312616689858416074a48ac91521d521ce2e981bd130912ee5fb8a0c87e7156c1f941478692277208fc82d023e21cc321800f0a2e051c25d4873801e047c28b8435106220d43a284bb0c72468443944bb8e9a11a20a3c745001f209c0074021a6222b7a007c021023e145c0078469106235944168147241a20d421a84bb0cc6497c94881dd213d12ee21a800f0042) (ReplayFast.packedGroup 6 0x2e1a980c7cd07a221c2979c413081e0b141d6513d953616e47178a829d8f3f241bb8ec6871b0e3489e52e5905a003a971c623108127b6199821105a227b28c0c33513c928be5179181142d4b7e00b8019129d4ac69588acca5bb167c4ee830103ee43ca96cc72f061e2032968cb3316514ac658a8adf19be2bba956caa5153a2a6490a8c80a52f024404987cb07ba21c2948d28f23a62ccc5588ef5156d48b60dd86e4a3d70f448f551ad81f20102862c0c913213efe3758b7913221c227c0c80b0b0d3ba673f8b5d1dbe1a6c34f808699233e04879498da34e482c8d691f88b57016c4a38632897f0cc4648425d84ba076a05ec16d02de0bfa007c827001d016605880ce801f016459884bf017a1d6452f8835155a4a4400780051f7e2c4c5568ee915d1003e58e8b250dd61a24345868f0ac625a4862898d001e16aa4c6caf9164a27fc4db8a3f0be22ba47a086eb101a3f6422290fb05b2263421e884506f6252a862c2c30ef6381c3e19238897f209c02c90c5097e20d455680bd0eb200147dfcfbf2417178c8724fbf817a01645988b1d0c1a355c7df50c5897e4a4405e8893218912fe02c8835155a2cc405e8ae9097e2c4c774c6231dd112fe9059291017a224c25f498d8dd6203416b82d9088a18b46438929252e225c51a898ca41701645748835155a02f458e8b250dd62cbc9058a7b059648b452f520b8c1a016441a8aad166202f49568ee990822c4c5748fcf163a2c943758445136e28fc1bc8c87124620f44ff875914be126c774920b087a46ac10582d71f6e309484285310ace11ea8d5cec32356225a956d29107ea0b1431d913b1126016441a8aad017a2c7459286eb0eb2158c0de86e71962173c54a8f411ad54a862358c24a52f10f42be880d05b20b5c44b513d84aa07dc89e529180b22b0a786c1a31e194a2e08f851c9a470b0c3e18d22a18b43143ac526b818a331a928c5e91f8d492e2b38a82a48b1e841ce8852897f1d640de84be92e300644b85233a2460f14208522d83d60cd4497c92f101940f64798911207a323a906caa1059629ba8facac70ce22b2a8f6cdab15a147a63758c3d10ba32b46515181813e026450f84750955453665688071a8944de1738588994743bc6514fc38c5a3f0a271c56109c532662c685850196326267bc6750cee3f3c6518c8719ee216a877c7891fc533960ee8ce4a0c705d40374059904e016441880bd16322cb4593877d14b62c8455f906319ba29da831cb21164e35248f68a90a0ab1ed423c872aa057089c194500586760c8a433c5510d69095e12b88669de700547794f6389e61aea149cf3710b60a4c14e82349dd3078c383858d0b0a057464c44e38f26047c2714ed98aa21af270fc20f0f6e441a676c5050e11138e3c984e319d318ec28e49178f0e418c87d4359807a00ec39740599062016218cc5031079031e1bf902a80b302f43ac8d6506b2016458b8a59018e0c644138b29163e21643db8c3d135627cc519849b1fb2003c2d58b0d1a96245c5d2c6270f0e20f248bc05b16a224e459c855103061aea2d5c5db1ec5003e21a8ced001d0c6652c8b1f162e359441383188a6b09f4674431995c62ca44d589f314660b742228535161a28cc4f989ab187a217442c87b7157a0c645798f11222e159c0c580b50b5a0c340408a1d122e0b5c1e04535a21a188c6a58fc11c3d0c663448ed8818f016458f80bd162e0d646b28759104e2ca43328a59018e4534586867115e60c641998eff151d0c66332914d161a19c4579853514b2172418c8a8f174a48342df847f0b2e167408280410c8248b455e431984221cbc18c846b01d2170a29ac8570b562bcc8778abc818f149c7ec8665135627cc5198ae3088a031c1968333151e14d45ff8ee91f762bca29ac9ab13e628cc1d888571dbe1cac579852f1dd1031e57184450a4e3f6433289ab13e628cc2f88abd0a6a2ffc7748af31db22c3433b80c70102078c10588fd20a93ba63428b3917662d4276cc8930ac63f6480285cf0ef6430436f40c78cee031a29acae31fb226ac4f98a3310ae14d476c8bb38c5a24368478840888b11143c387088a6b2b8c4d589f31466215c3958ed91efe1114315853480b30d6405e875900b2295c58a8bb31dd2269c4f78a2f05ba333c51a8d57193e07a428081611146243442c885d0f623aa41c04bb3962a17c45d98ee9904e2c8a5d9c665134e27bc5178ccf146a355c64f82750c1a14040b0805b190e24cc16d8b6721521a1433b8af116162aec2e7856311261b7a16dc52b176501661ac80bd0eb21eac89b805910b2209c501897b14ba333c51a8d57193e24f429390eb04ea14040b08f7e80b3359424d882721d624f45dd87ab220e082c108820f10b20b7402c91f5031e14bc108820f0076020445d8917124a0f048fe91e9101901662f88a13031e14bc01d88e9117623cc49291fd101a460416d805904963ba28fec52f0b4a108c23d51f5941628ec8f6c33b220947a616c835d142a10845b1518186a6327c56042db922223cc16d5137817a29541ac91370eb145362ed863921c944de3d58ab9196644dc42c866523aa312644987f5837a2ec2232c5630b9e1b7a1acc82706b10b6e16d800909aa1dbc3bb878120790d6605e835913f628ec5918b1b1652297492e8a7910b2441c1078211189224f21acc7f5017a)) (q (ReplayFast.packedGroup 6 0x4da45314df795762a5c71f8df715614a764068f8390de4ce26fbc033105a37dc6c38a651f060cfc55985671b622abc23a929c9b631d5c6d8535d83aa089a7c1c6651edb38245614e3f9eda3e0c5728b21155238fc347868b0d1a3ed4007936326ba1bac3798b19164e4dae44982c30f1e1f0c3fe4e3f9f0638fa9b1cabf1f073db49b1936b0d161a3c9b78abb0de63e0a9b5cf6d26c61a2c347936b152e4dbe16e80e6a6d73db49b1868f0d160b749b580e7912206f41a685eb212e37d487b812b025203dc60b80e705860f2c5a5536d8ea23ae29b5cab124b22aca9b2c8031af735ec3fe53639eda4d943329363212e4ab29b4c82d00094d9e00a801926cd259600a8019002e25929b3c01713894d9654b9363905a0b7400253618eae356e2f68d5aa6bf3cac7df4f6d80662c847b6803315ca2aa49aec2cb222e2bd27b6c6f31ed938fe5728e3f15514d6e06586250b0d4d6606585869c7f2c3c7a48e3e8cdf201c33748ad8f6622b289fc6b1045d3dbe1cc8f6e97cb15a489f438f871e2f927e0ce791f812fee2998bfa8a9b39e42a6494b9f16252a6cdcf8b1b35013642a804c978b0cec5e24b89813a2e22823c48d1fed348e10890468d9f1b3c6915277811a49da8dec6f32379450619e91409a83224c6a051038e9a440a710c2231c413ba619e8ee8997b1bdc65e4cfb8f4233ea955c2cb25554d5e349919e8b330cd42cc4eb784463ada922c88924894c0643e930085b713d416d481385ba204a9aac33b16d148d62a1923480bb0a2c02e47978f2e1c6a3d7c7af042a488a9a9c0ad259d33de08890da8067209c0194811900a379c2b24033902200cc5de8cf7069a4d4467b833f106220b4869ca9715764d4c5614cf7902220644478ac1156e2a5c55d88311562434c55e898b1426274c67b5353957a382c87550d3a1a62b0a9a8cab115822adc3118c08a1a720448694cab8ae632aa9a7c1fb21394d3628b871880672044019934b911e44429a4c88d268f17ac8f4c34b104100ce8f48811105a00cc4188ab315762abc56191ff157900ce4468032a68b0a04402534383ba0c128f4d1e915754d060fd8b6aa3d320b441891e9158527561a589d49d7322442f58eb8a67f31ec406533d850e01ba99dc80505561f5a99cc80b16c20bfa991ca9515024c8c54253378a36144c4025335800a2a9281acb0915961bac81a533195ae3d045ad4811904e204295cd2b916394b7e2218ad6a53b2fac07485b0a52b005496f526585a229fa408c83110210ea6071834b0bca0ea2923c5eb1d3148f617e81dd16f547d60ea8042a3db2a7454d8a9926462a8281aca5315da4b245444e9fa06a293a6f7cc4d149d2f168be8e9e90234b945e2888f15764b945e2888f15822f143f4811f25ca223444788110ea237bc94a8596a3d32af43d592a4978b20b49728751178a491c8f48aa5162a2c9458f8b230efa47b48ee8e9b256d47b62e5881b23da422c53951ed86922aea8f4d247105a4b943a88d650eae47a45988b2924ba4994598923d226547a69238bc5105a4b943a88757253a47a456b91ed15f23a6c23a8df8a3db172c8f68e0714be337453d51ed9a862b0a8f4d2e50eae1d444168bc5248e4a7499891ed23ea2a9c4d589f314662bcc586867123d147d69728757178a20b4923933123da1eac99a92a4a3db47d48f653358f564b943ab8751105a2f14923929d1aca4cc499a80050692441299acc5115394cc62e5913308d624f455380051a862af294ecb1d15464a740028c130b964802923cbc525ca1d449238b1516162c7c5708ef51645491e5e29331158237be9728751105a1d5c9239203157237bc55e5331978a20b4972875726622b9c56a8ea123be4cce66f8af699ef44343c1910d0f0a33dc6d55331a5ca1d444168bc50eae3a849014def8f5637bc23585d90b79480e685920315a22b348fb8d56a407480c58e8aef23aa337a901c44323b6480c5798b0d264719c466f52038efa1eac63f92071079342e56e8ad915d24ca465d4bc5a5ca2f1431c85dd0dbe165c3f5811e978b2f1497287510eae2ac45608aaf15724ce455e49e1996e27825e2d2e50ea21d5c8229337178a295c58a8b1f15c22bc45678b230efa41dc2218edb14e52f1699b92e50d6220b43a893231a160d0c5d483230ba22f141039331220d342e99b92e50ea24114416875713c241dc685846b24062cc45948a5d1a922a4a901d33b2666480c5258ad1266a2b5a99dcd6526561caa901c44324054cce5718adf149a29a43be8cdc93c34cc44f05323a5ca4ccc9729045105a1d443ab8d831d424c8a99bd2e50ea241143ab933726494ce62218a34a66f20b497287510eae32dc999c5eb175112e625c8a9aa64735949998ac715ee2bcc56c932315dd4cce6b29333196e4c92999c3cb079a2e1c00b8015003227144b2894f2646259a65bc5a31aca32dc9998c5114962b4499acd4915014cce99687ab08ea296464e8a8ea6632be43d58af2a65f386453d532d95a21eac56b532ba3ce2c72994cae30f562ba2992cd65163e4c94591532785020a1c2085325962a2b8456793238efa31f2990c56122754c7e1978a76a18b032c862531d87a20f4c7da531b83fa1c7a913c091244d33b62808ceca63329c43758a72a62f0abc1ee466f8dea1bdc44d8a1d0cde16b298ac195033e04a2989c3d107a6) (ReplayFast.packedGroup 6 0x24c2a0860b058e20dc3c78d8ca4fb04e493e54138e96480a917c74b0e321f243e38e3f085a114422a80190e8237d40378225067e06ae07d81ab01be04820a2c101028a2fac061922f01b2145c03754118d261b7aa07c83d108213e40aa9118a81b184c41a8ab4a0ff183483f489d8b9622745b7540b81220684a04cc3f226532462f28c90a80f1d2c75c5405a0322deaa01ca95164a084462e540183fa01ba9ffc01f27fb075475d53fb8f3234d259dc46f08e62cea9fccbf1160a2c443078ae6a7ef12d46fa53f585922dc29f9d06d0df21e2a9f8cfd3059a1e2c9f7c6fb10194fb62a084eaa7d7068466c4c0b95ce2bdc582860f18154f9e9f493e70b0d4fa62b4856715d54f9e5f8860f16094f9666781e514621bb46ab8c9f19da0b8c1bf880d115e22f47d6453b8a76151c37353e3815e05745a650e7a6f21ffa25bc0e506961794873812a85574f8438c8093055612dc3fd53e18e32379c40284b7896e3baa9efc569160d4f762df80fd26e94f6e44390288e6711ac1038732a7b33d043398af8830306040bf8314a5bf2ba496f8b1ca7874f0c57253d7850a0a2c20853d583fa1c6a9e9c7830f0a22ba4b3c019002a005c4b34c6598ca0c4a9e8c6ed15714f3e00c9388a79b1e743ff508d81fa42329bac01526e925be4b78584a59b21f496653cb842208ea4c4c8af190e227c4c480ed1c994f2613e8260a78f0b2488b53a381f64e8a4c4c8b7112e03b44c453c5807a00e486789dea7872b4c2218b18967f2b7459f8b08a1472af45ce8a7e8ce719cc85153c18e8e4cb26b0c0391ac14efe31185671a963d7c788900b0d6a1adc29193be8d1b159c40686f71ebe1a34788416f881a104c891913b051605bc1d653bf82fe28429ded2631de14eee5858add1596337c57653b9858a1ff208dc411023610329dbc2810ffd4ed62ac87fea7671d3497253b1940e406c50153af810e2d948198742a75b2ed458d506980ba41a29d5c1fb0e3d13ee28084fb0d694ea659486ed16354e9e56a8af7184e2c6a9d2caed18fe2c229d1c33d064940de2ef9036a7432c549cfcacd273b3144577539b92c61eea9cccdf502414e5e0fc871aa72b038c18252c9963e2bcc56892c914b14e4e58d8a7920f629729c8ce3d05d94ace9598aa0967b2cf400c444b8896128a81ad03515714e3e5938b190efa2cb29c6c4810985099e43a8e868407099c101538b837e05b40b8859a9923035c2ce4b358bca4394071834b192217941a58b35023e2072887c74b221d4e26248932ca70f2dac77881ff00da1182887c7c5221d4e161a589d8a70702f40df53818fa6122c39d4baf911e2eba9bfcc6d002d4df63bd8f08a6f7150c2a3873aa6f30aac153873ca6ef110c0f58a4aa6e7333c9b94b65a65a021c5b2873c8087010c0228740967b122c59e53758032005c86953739e3e2b429b8ca7105922a2a8c7d18f13e14dbe56f8aef163a47547af532d8e8228f439d45418a8214f439d4b7786962dda8dbd123081d301e9968ace8067003c0738689106a00ca271d1b71bba1de2073c00f01ce09962f3888d180d039e00788350066099407386651a9a138c9565369850620129b3c01f1de14d8e15f92329a170d340de8d0aa49705b420a4ee9a4962a12007c82d001e3ba4999c88f1d414ca69948ae08b732b842dc8ae2a64b26ac4f98a3316a54c8e4d189eb14562d4a869c04500821712774c8351dd220c48694f4d96463d3458d4ee9a646003c2ec8ee8a64720d44139350a5d320143fd82ab058d4af63be8a74a43b210441f92d10efa474a901c34b1ecd47a655d8a491a922af2866c04100860c9a862c6eb247917d644785f4a083258c3dc45b98b7232ca81ad2e915813db616a889e87ab0f540808bea9b3b1e6c6ce4e3f80d207f45b64df79ffe433417f81fd01be01ba6d1c71f023e1c6a6aec085182e35747f24cb788ee368a51ac8a7190e012c0f3823c93c31d4474b400f901e20d4007496fa18a0baa346c0ef2579138e41380330d1e1a2c1a48891146a1a3405484e326491a36019868f0d1625bc34689e1196d25be1a48891208245f419186c912de48724f0c0330d1628d4346834911221a3c6fb916b13c2138e16187c30d9e105489d84e31b8137de0198a350d1a19942b38df71bf6337c5404df7963a2a543758d6a996f28d41a4889126ce0b0c65b904122fa1b242094cb795b232dc6fa86cf1a1717ac87b40e780660994345868f01cd09961328a96946b1d5c44685e723d10996019868d0cca22349238f6c801f09945728af516422c3c416800f146a1bac58c8827189e2cb251ac265105a2cbc57a8aa91c7e29dc51a91d7161e209c5728567165a37ec3118a9106764a72627c623189e2f8251acabf04cb38fc6fb8a35100e20244138d0b16162b845788265164642145f0910d162a10d43bd8b9a9a1738fc6fb8a3526c61bac81a8d0b185e20c46b250359a9a2a8a685ce3f1bee28d49b1882d0dd635345778a8b163a31345844a3580661994685882d164a4adc4138b2315c2223c6178baf162a1d5c5678443146a20c458f4d0ba6c620b46859034a3db12dc38c5035955a425c8f64d0b911e20b441380330cca342c81a8c2f175e1d5c418920326662b5281ac033105a199481a8af91bf62a1281acd4d1a16159c4168ba10eae40d46b593229a1720b44188d0aa6c7)))) (q (q (q (ReplayFast.packedGroup 6 0x5c4df84010af600fc7da8ef3002225a449d8919182e02145e28fc9066a25c4404905112823b1c89f804d1f9a4824722884321160bb40a990a092e339c48288940927f202c4038ce710ae33d2200c015002e00644b8916b0ade24fc200883112cd25c6008840112ce005c00c80151bfe434c2e388310d55100600889690e46005c00c8015008a305c6d5893d0cca16948b58b8f20b1004660b8019002e00544168e730802253c008856f0ad245ac4e28bcd12e2208c5c39101285927e6779803f1f6a305c00c8017010a005461380a68023006400b80150802253c375880d00223f248638c170032005c00a89bf1852029a200c019002a005c200803f1f6a3bcc00b8019002a27e44e2882d1ce615a449d8919006a305c0428619216a42dc41e858502ba09e42818b51144225044e09009184e3f941088e2f06ae46fc5f2852b0bf9288600b8019002a27e44e2882d1ce642dc85a815d0c3220f413c8919127615a42c285031166255464388d3115e1bfc01a83511aba370c20d8a2117321e2a4fcc823170e20bc00c8017002a27e44df942f014d402600c8015002e250460b8843138230a47e449f98032005400b8941007e3ed44168e730e463bcc022893b123200d460b8333042238bc1da83b31f7a45ac5e68b8f20b225c44fc89650cca2ee41bc854c9f7b0ccc1088e2f07660ed41688b9524be27b2693c21106661cb440483170626062c37a87311f6e349c0768a1d112e40247de542f810a305c1e7832a984f0cb41998c27137d50b64158966a21f180427c883ca19b3c8c50886b6a18f006400b801505a2431a613c3cf065100fe053934b0032005c00a8ef3219a3f9401f910f015208443ab875112ca253ca168c2722d550b601f8019002e00543a8894f0eae25944168e73104650bc5c389c5270f15a4685c61916b500fe00c8017002a3bcc44790cd1fca00fc7e4834917d6342c3ab875112ca253c9c38cf322d54e1e05492258422309a685c03f17423f2201fc2dd002e0064a168d3d106a39cc84b9225007e4e1c94a403f92ca005c00c8015138a15a4866803f0886342c4b8860f0b09489600b8019002a34f416e803f182e0d342ec9224a70f1d449c3542d802e006400a8941285a43347f28969076e3bcc19782c916b202a2866c019002e00540538343219950be2e58dfea85b005c00c8015008a02143a58740a85703840dc8122a8532f144df45718ae21be440654279dee352c7c8542582ee1982a11c5110a2e1b92a09c5df1ee14d96574862316613a469b28e9122e94e0e24685bf01f303f407c937f008135ee1ea93790f9235ea901c5bb03424cb2837cbeb067e480a442c5cb069612dc0719413024e04ac442906e832b0d2c6808edf032a4e0a838d0711d65324e42c8665192550866398f4f01fa45daa0fc0c501c6161c574541d89a21eb43b753f3911e17941a68ea1212e442c4108af915ae2c943a88a5f08ea343c58e5003944620b451f40098ad242dc41e858504f205742818c871146016c464892112ae507c00480cd05ca50749f9880c801300240579002a83f15a42c28503088610dc3c5941d019a02bc056880d0ec62f92a0ec5850a063cac9f88896a83719c43338a95105a2a1aa0bcd670b3a117c32f54138bca12dc59a91a721ca145c32f4e918aca01b41634c9586962fae9a4874b1742099c7488ab717d62b0c3358ab497d71d2c5d08c9517d62b029c2c24706c52fae418874b17422fac021928e9fa32cc43358b049d231d2c5d08e9128262aca748cc950e962e84560874b1742010c5f5910b251e353c2358f5f156130e64198abc97d73f4419f910b1fa20cfc64a82670e964d240218ba118723a440888bea9d234e1461c85d9067e0c049ff89dc97d730e42ec920727f22fac1d8883125223a445884b5796ae2a4aa06d40d15813f467e885e5282d506600f842d20e5266644088530f422d243cf80e50b3e266400f8462a82f4d24901882d10464fe29f4c6ed1579480e3a5920326921d2c5d08ab727d2010c414874b17422b0455c8ab115664e14557844317c15056576856715b94fa69a4874b17424f465618ab3156e27d460e53498e964d229e7c67b1ebd3d067a0882d1b494e669e88abc828b12448ad8093028936966d293e915b127d64fa8a96a54b38945494e079c0e2cc293ecafd160a1df45805235a16a1624917cad508862c6a7c3c67b1565363657e8adb16022b240b4c6ed18f905163e391748087010c3a5834b269d010e3a58043003a051419f81691d6632347c3848d085a122c1118df50e324f3c0d58c3482d3363402187d9245d05160218169091a010c0b4842d02893f461a58fd082d31d2c0b441459b1a22343a58043003a2e8438c8c350fb2037c6468225011e04240a24da5a7d236927ffc59f00ba0bfa6c6c74b188119265608619156115064fa8e2e80871d2c0218c4087ab4de43244169a0e23ac20a2c34b270a4e0c9cc4043911a21d4a09874b00862e840b4808f028a49f408082250e7a1ea4952414582d2023c04888751102504c3a580431c7e30d4037871908b6142c2488d4f0e8208941ea8145106d05a6a09874b1c7e2e842a08169186a01bc38c845b24c636344eac093058d150675887c7278105a63a5804328260d2c06c806b10ea22043a58e3f17422f6417f8fff02d23e544ea8491246a) (ReplayFast.packedGroup 6 0x2af44148ac1106a2ad42ba85770cd22abc4df8979020616fc33285c108d615a44058a7f1426274c4c588590f521ec43d9873d2122081c85488bb1212246c49a88bd13822ae4225883d0ef61d8478481dd03a5112e309861d0aa6112a4e0cccf193e355c0f2827502c20e024bcca1313a61d145248ab90efa20f43858cad0c3e257a081d30b00222a5c41a8ab5105e31945618833157a19a455789bf156629fc50989d31316311490185bd01d2202c8488e4d062e081c39e87a922ee2164081867f232622ec0e088bc8cd315a45588ab312f219a455d8ffd174e1d349bd92028cd31eac649401190163194559930b14fe365c561882d104620ac55a8ac10ad22ac43348aaf0022270455b8bcd1a3a3bca4e0c6131b664a3c3bd8d34802331945598d97158619a45578e0b157620b455a897910562af44118ac11426274c4c588690f961f3443185bd0b7e00446ff847f02062adc4e081c11c89382e3e28f4e8cd3365c561882b157a208c560882d156a31945598a7f1426274c4c58e0b07620ed41d98ec715761f147798ab70c2636cc7e78bb90f0a1e0c2a68b510cd246fa779c87b0d2621c2763ce0b0762365c561882d156a15a4558880718ca2acc7638ccb90f6171c34985bd199621c2763ca7f1c160ecc1da8d97158620ac55e8823158220b455a88071426274c4c58ab70c2636cc7e78bb90f0a1e0c2a68f7f193a2922705cd971586208c560882d156a15a4558882b157a202c6328ab3261629fc50989d3131638bc18a8e0b01d22aec5e68213156e391645e861310820dec9e98db29c17365c56187c5105a2ad42b48ab110562af44118ac110163194559930b14fe38bc18a820701d232345e68ab922022ada6cbc80b18ca4c2c53f8a1313a6382c6cb8bff1d7e424405b8f2898cb4c2c53f8e45156a20b441a8ac3152e31942d3cdfb0b4e3afa632ca7f1c8a2ad441a8a9705a220b44fa8831157a2b0c98590eb101a2aec3768ab90e8a365c3d48c649c8b4c2c53f8a1313a6262c2b78e45158620bc4158a97157a0b444068ef917321bb437d8abb15721f143a28eb108d616c4076889b18ca16b433c91be9c8b15bc53f8a1313a6262c33d8e4506a220cc55e90d11b1e35d47c2894f0f521ec445d8ec7101a3be49cc86fb1d62227c23580ed0b613b1e16982d5113e134c7214e458cf638325e8cbd11d7d37fe2b1882f0b9e1a4c94b85bf0dce064c00a4d5d83aa0892613c74d0f8a0f548ba4c1781c62fee2ef900c978b43cc9054a21a1ca469c28b8fb2937f2b0c53f89bf24ce2f4c42e90d110662adc3328ab3152e174c7ea49bf95762b0c53f89f510662af47c28cb30cd60c2c4df8ab693e30b444e2ccf5149126fe3d586f318a22acc5cc8c930ad2171c55846a983ca001c35482eb02ba28924d2cac3105a2ad220cc89b1e5e10642c449798ade15a455985c9156125a63b185fa92cb00e401d8c5d1395253e42c82a110b925361a3839b081d250609992ce913315a444c48bf8cf616b22d2ca951aea2a121f2c349067f224441040a9964e20ac59740a787b60052022c5190b2d00fe04983e480330cfc17f40178a6a0bf200ac01512d2169405487c5014100560538b871de600fc45f8967197e4a542d280a9002e006400a80450e8a463a49fc78506fa20fa49dc62b12331e0c41e48bf8b4a02a43de80a0807f22fc0538b87127e0ec401f85a501521ef400a8fc9002e006493b83510b4a02a47798045127624644b390730e8a1d344a78965193e355c66786ed195a05840f48e12807f00fc7798019002e00544a088bf076201341db8fc924ee26fa45fc019002a005c2d280a9008a25e442d42fb85de0bac0ae8279117d029e4a68ef3007e005400c8017014e26947e4885b009a0bea4bcc7a913e125363d4893f802a006400b85a5015201144f8468789f616122d2c035014d100610891ce806b005c00c8015006a25e417d803f1f6a3bcc00a8019002e00d44bc89a51f9200444b48c17010a4a9c4df882512ce1bcc49e8e7108020ec41954401802225a43d588610b4a19946ff4035802225a4779803f1f6a006400b80150802271401a894117f64a9ca144035802225a45e2801112d200d46d58a20806b309c00b8019002a10044e2803f1f6a3bcc00889691276246401a8857031e3edc6ae8e450666084449f8ce71a4e14bc40486f5114a0c5c44f894d015642d42c386230d0d391600c8017002a305c0428e449abb00444b480170032005460b80851fc9309e00b8019002a10044e28ef3002225a449d8035182e02146ae8bfb06a2309c7638859031e3f347f2c3bd1c893f3648988bb078208442974ec7802225a400b8019002a10044e28d5d17f6309c49d8035182e02143da87b711760efc722d051137d2fee01f8fb51f92031c77983350032005c00a893b006a2504763804d1f9a216c5fd885c9abb00444b480170032005449d80351aba216c42e8bff0f6e199445d86851bff4dd48b54d5d802225a47798019002e005449d8035076249dc7f28211077a0efc29788ba984f00444b48bc5a1d6288641989668803006400b80150802288416482d11f924bb44a04b8f876230da510ca21080114be61e87b50a5e1cc2510cef3007e3ed400889691a92259c00c8015002e33d41db8833128125c640482cd059e227c50a88bb0f6e1cb2200c019002a)) (q (ReplayFast.packedGroup 6 0x4fa6440881710322094414882712620d2c1a685d9068a2ae46d28c7b27d14cc641190c31626183c99853e9a7d22032a1fc091011e1f5a9f0ca470596290a525ca59149647fc52740c3818602227a8cf5114e14f7e1e98410a7ab35944064101955a0b2c53d404182020102998cb1d26622ba29c1cab10ad22ad28f8d3df15d1472e9ea8afe9e670edc8f846318c622bf2498c7511102205c49887510f32220440c834d055524c649887510f321c6c1408719110217746c58853270620641fe81ff25d2007c8e549318f321d4444088170bd64f82153c2b5054e1ff2155d3e105561c6a16dc5d50e9e121c79985471f65092e295824b11ee24c4040868105b545160de8893082938865ae80ff1bda38826cec7531b39393e16183d1082519a63348a43287e29448a28a47000a294c7a98e4ea28b19a45298e3b1c7a0f0c1968edf149e50fc5289145288303a44b6543f8cd220b40028835148d50f63ff84050ff550e652c877d14a9452e22b871e8cd3290c1988e3d1c760cb444981bd237219a48a585df1d9e0b1420a841300ba0f3400a855b26121b9a8a5c1bd0cd236a48dc8a4d1bda00542ad914b01fe293ca1c806d00d20b143308415082620b402e83b114be48fc4da54399b5229741fa8a512872103ca1dc371216d50e61d883cf21a2297a8a5c1bd0cd218345218a5d2296103c1e18843148d452e0de91b91bda00542ad866900ba452c1d883cf07d6297c91f9238a29705dc0de8413050650ea334c1bd2372290c3349439002a0f3407d840f08260a0c8a585e91bea04840b9943ba28a0eb28a5c1bd1f8e452aa1cca5d037a25ec501855b0dd21b942e985df0cca1a2c34b8a4f1d3e29345288a5f0c3217f42fd8841107a43444a784f9030e23fa334c1bd237237b400a855b0dd21b942e985df0d2e151c74f8a5f171e103c334838b0f3e291c6a08825059629645cc880d14ae1bb43a28a54a86f214c1f59308a3730b0c8dc4da9909e36a46c554359046297aa19c1bd11120d1c1cd84151ede0b145a48d8b285d50c60de85e90dd1073637b880d039a1cba652c64d194950be1cd942d9116214aa14c12f06c939465358e510ce220b453d53d596b229429a0c01f2681492e1cd8b490fda492c17f42ab85564e6614082c6a723362c0fe9288a7071e646a688810ea2205c71f929527c20aac1635367858e1ffa93bc0df24ed4a564438d8b25d2214c2b083a2a4ef0cf417f40d981b202223d2c7a527a9497e63792e8a39312bc8e4522d9aba41f28bac69722e947d62a38cd8a39f1fb420a519390ee205a8c7d40105f945de3388cfea2eb1a6400a4c1b8922456c60d516b8a86068400a507da0fa1d0475d926326cd458600f801b23ea1cd438d47c38f821f0c00a48839106491a899c747222100fe048803ea24303840bb859aa1e717941a580e3024d434e247937b226524b62f2892ca18f056c50843e38122024c1f150bb8d460052850c66b156d41665338cdf14d540260b5806e81b7036c0444ffd8f6e0ee442d4fe5951237ec5504fd5912648b27e6c83108621de2771c6f51dc500d61e983d100691f4600a821f04b61f4415c4fc9891a3ed62de86911f67170490185bc9ef73b3c8b04f198e361c640fe845f00dd3b1e072864f0b35391614482009bff4dec9964d97907a2cc268ecb1d161219ac57e408d9f16268a045c3c700290226044808d01160052653d2df23b5324e3c985610ff5319689183c7082120861a685d9104127162f590b293832b9430c8b0292f31f244bc49bf9e3217124bcc7c7002919a6445839f081d16d6403803d007216d22a6ca9d05a22a12081c5970b361164072806e80234c2c53f801102062ad44168831106a2b0c55e8a9713ea0b448758abb0a82081c93f87a9191a35cc55c410394fe040c5608829152e208c56189f518ca2acc9858e0d17a63afc3328ab701d24672081d30b14fe284c4e98103157a20ac4198ac3152e27d4168854d155e26fc3918541149208348488c768a9b040c55e8c65156615348418aba8a9b29fc0818abd10662a5c168882b13ea2712081c1030eb620e42f88c65156618343248613156e171c2cb84350a9a2abc7bd8459089e2ae4277877d0cd243ec55d4669974e335c3a68e6f240515363ad88390be23194559860d0c92184c55b905b0a9a20dc2e38597086a4c2c4df8669194e2ae2334cc651566416c06285c714fe1d14622866924061a542e0801516ca4dfc725919301ba02fc532836f05920dc49c846698e8a319455985c7089515362e3887b179a1a4c08586e28207004453f8a1313a6262c6ab8841107a2ae43c2878302062b0c4178a9705a2203477c86fb0ec63a4c30041038f061dec3ad88390be200446328ab314fe284c4c58855106e0d440818aaf1a6a1d4c5588719086a340c332866b0b162adc0ae8b412232448455d444b988a4e0c2de41038ef64c2c42a89bf0e8a1c6421a87830f0a00446328ab314fe284c4e9898b0b0a2ac45028103156e171c68186650cfe1a042df80e90896216c1de8b3916a2053c1bf806f1c7e2992225c7a910ae42ec39e41038cd6373c4a7854c802331945598a7f13a6262c0088a97105e20cc414883515862af45608ab50ad22ac43348aaf0206171c55b866b0c2636cc420894f1b9e1e142a6410398ca2acc985880700222a5c4178ac31066) (ReplayFast.packedGroup 6 0x6661c2838f06760f0c6108323003a0dbc15681d92792312a00ec01d0332006a00ec0c103320072a4cc6c10b2e12bc93154978b8e123c2de53df836a4f7aa4ace01253245d2a49c51708c542be61e87b5215d52465208322a91f110c403870d18fa07ac0f681e51d86229c64384ff009212b2a46ca6313522aa453e8c7b06620bb2a45c5d3166d522619882c92121521e3da8bb6a90b0b241988dcb86fe372c420534b8c1a3f1a19fc343067d26a64d4874b26962a5a859c5dd2165520e0ea81fea9031d3c16d49a993522a5a2e8c5d1170526a6a3d89a8a8ff17745c1c751170551f644e859c935326a469e8a96935300cca3e8a9b154a26a454b547da8fa425c54b547d95462a6c08e8aab15322a946bc877d10562a9a5dfc66719bd26a654f856915460d3455690971532110c44c8a9d0bb22efc4d48aaaa8f70d345cfc751173d05f60be8aaaa8f3179440e547783ca51ac7e95475837a0d04209547399da39020bec9870ad2183c2c3884102ba161441e8503141e09e464388d30bfa02b409a817d0d6d0c663158319199951c648b852716a506a60c181a8a8df19dc0c186b69b8b110c6e24009801242d2a36c2cf01920bbaa35c807101624baa34c5c91d01518e0999384a8bf21fca18538585a2227c44d88bb237e4e12a2ec4870b9e3ed2806d00d0c9a03847b88be91ef64e5c06b545b8082507609c80c2a7cf177c2cd8f7101ad4f8e2bd93e6a0af202482b53db804e4f8a8d1c80f00991506183854082931bcca0e40dd8c9a4f6a044c0dd011104fe09f8088827304e4044414382860222082c1050111034e069808881af035c04440d581aa022205fc0bf0111007600e81488037006c0a44f4387b6021a715c64915690f5e90980ff16ba0f3c1ed83d907ae38ac04391a3289e459411381fb22aa208c17e80df186a49047a1544f8906175c2e150018ad24002a26c0e10c9e11742d054458cfa506e0778f10a7ef2c14588866715ed4fa606290b4a77f15a4558538d900e339a99fc1fb03b5470e8e18ae0a67b4d94589414182820222998d34f01b20bfa98ac56717ed4896228938ca3e7180c21284d6a39f201c41e857d0e1143ce28d840f081a05c4142806e91b70bbc2c48b731eed148e7af8ccd0d6e1ad45b981a90a46236c491847c9a47253c9df4c918666349c6918c9d01de201c40490571eb2374445d4b3d81c64d5207bc0fb01ee2cf236dc15b02c21ada1d4c6130cce15bc6a588410ce63b9c35b83791cc5064e6fa82968213038c1a58df5096e04240c983a908be351c99e830083271b6c6794109a1e60d2c2f28d09032632448d38108a23f038c92150678c4e20f2783c2c90dd60cbc7834d55869a35527b3c13116a506fe07f8345166e06fc9fb8f66910b01ec03e87b8837f0c940948127262a03840df46db8696176487288850db63422832d17b079a1d046ff832122c936160d18b649833038c83346b996161ae45894c0d92f21cfa5d5ca8928362a1216dc2db18312ea62f390b2967b2cf40444b85891a1cea4ccc173050e0be41d24931856608aa440d065091e330a2c8c4d1223d047644089991d1620a42c8811d28b64fa43a5893115be2b8453486eb1ce22a6a441c82315d116464418999068622045d4882727d224c49aa85910736492c4298cb90daa514c87e81111709266608e944f1561220e441899927d224c43ab8df528992666441811d1561220e441811d27d21d5c49891f313322b7c5628a4d1506489456c4883823a4fa43a5888115c23a2c606811d27d21d2c57087571bea24c4a22459191024fa43ab89310b2121369958baa889b2d6c533411da7d2047441488250e9624c46b2945b267e4fa4a2f945b11020d241cd924b10a60bfc3068b60823b517c4408ba9089a213408e9354909b220c41288290af6516c9f487570e9624c46c2933128d221326c2c8811e2d2136226888327d224c4a2f888117520d0c411857b104e1d5c7189331022a5184192444d91064fa43a58931104a3594414945f11022ea41a188230af6516c4138757237221348e7839f073647cc6c28e3126621554a31820728d251aca36945d14e22a8c165844ca8db1cb4567545d9d2a5172a35cacb1616314457654699aca38647389292a8c70c8c19383eb1a42518a8e7d45f0686220420783b127d22134429860d11062094411857b28b6209c3ab874b126247cc718933110c2301c5ad932a909b21348e746d58daa36a2a32c651073d518e08a841328c30ec44304d859b0a0052a2fc82327d21d5c557945f28c620a49f4874b110233cca309464a8cf17ac62c546594fe2aec5598a9705a21bac88b5461a7d21d2c440945f19e6209c9238e3128c22acaa31c9311571517657e8a5115fe5174536546199be2aeaa2fd3e90e962aec4988ab914922994a2ec44319b5516e413944f1b4a516c2b491f31569516ea278ab1289e209c8f98da4a8b32bfc2b48ae0a8af2bf42b48adea8ab29442b48a4ca8a701b4034865b2489513e4408e9b289d51465788cb315e5513e9f487571bea24c44cc944d981a51161d49444981b22046799444933322047454591869230341cd82ff0b222662a25ca850ade2a1a25cc4b915d151264118b1ca88f20a45515445a7d21d2c55d882314ca292453f8211065e15044148a96a7d3220440b85e527d1510e559856f1569))) (q (q (ReplayFast.packedGroup 6 0x4b0c6a58ef703523c8c4ce48dfa41e2c220d4c22d0a0a4b0c42c8629133a1ec460889ab162e1e2445188df0351267642c894f10ba27e40c183bf03161aec2d98d9109422cfc58b89a30f0a4f4c5a888ed11f62674a1c4b3f8efa1e244d5930e93f3155458b8789264915563c2877d2645020e449855b251a1a2c4da84dd010508b62d1867121e103de4498ce9136a020e03783f51fa9003e3bd832d206a020ca1c822d001e4e3c19992a513f237b44bc8b3f24262f3c95d8323022203a400a822124f6122c39d855510fa381c4c0927d023e03da2aac0832872003c9c78333254a08b459f9213022240d44fc8ded065a4aec00a8979179e0c8c110927b09161cec0748ea306e20e5c89d90fd0aaa136c6398e07105a527c93e911f27f215bc7e88d2f086531ce3bd884113021834945927c967f27e40419439001e4e3c19992a5206a08b46f68979065a1dec1d883cf22fa381c639949d1bea33dc6a38fd119623884808927d17e215a42c28bd3167d32c63bd9035045a27e40419439001e4e3c19992a51bda25e48be8c7319ee52741e78e0707620cb408890d110ba307493e8665196206f4878d20f23a933de89d83eb232d32c66a38cb119ee0b142ad83f51bd131ce81a80832872003c9c78333254a0f3c703822d13f245f41d88ded12f20cb43bd889307de0fec1fc8d4718e633dc3a693b499ef3f4408885671bea17bc09580c5183a2cfc2c44c73810608b41969439001e4e3c19992a5206a0fbc6a38fd107f627e48be8ded16ba03fc710822124fa15a463991651bea048406280d50b1210d470a49f9845a020ca1c800f271e0ccc9529035065a1dec4fc921316ba429c0ea8cf707de0bf267bcb5d2426429c0ea842f01fe33dc1f582fc99ef379c984944f0eb127e60419439001e4e3c19992a5206a08b41968ded1aca044467b882d10fa0f3c614927d064615bc751839721fa43c48dc89f90f96527c88f8bf1253a3f42907c77d161943c6614810b24853a8e207840d02160b149ce4cf7810604446b2822d05ba40d470390f11fa2308c9e28567262a051c67b883b211e333445f8503162e28ac58a932b22323a8c8754cf79fa24f140888c2310824874306862d037a33da878c083001e4e3c703832d045a50e419992a5223e351c0ee837101c63594420860d2416167c90084350e1933de45f9251240122fe3be8789146651c458f41478d0a43c2088caf30efa2bba007c22d010640d41969097111e2fac7508b87001e04247e8803324fa1864a338beb006636942c2844309d9003e4478beb18ae491c74d800f0332051c45f8111063e20dc1e78f88917f06646148836828f33dc0a3422d810650e481a832d257a0cd49c7888f1d0e020c81a9439257a0cd49c7888f065a3ebc7e89097170e3a84019927d1b4a18645ad8aef162a11d411688bf0bd635547034fd195c61df456f4b8795a21df456644ed9cea4ac2116c58508862bbc73a8c811629039e4478e86810740d419693a9163629740418a7925360cd49c79097111e2b547d78b7b15cd020e52e9035065a020c9528333271e425c084888f17d62b9c679822c81072ca481a832d0ef6039c43e88931c0e2c4404183b1183a2f4c42d8af7160a388492e40839622484c57b91df1ab2216459187a9064a03a44c080830b662c14071846b0e76047c96e40e7865a40d42768e0701ce10bc7a68c3101f62e1c95d91b924ba06f47e84f4d87960f3400a442fa2fa484a073c4ed085e40d43bd8f4d01ce2d74a2782070a8e527490840e79c0e2ca490780e69e9b10bc276903501fe3d32907caf7012225e42a38b230fea356458840e795ee1564703832d01ce2ca43bd949d0ff62c8c92e92e524fa19ec659820728c20ca27a6caf70ab2381c19680e70ef6483ca4e87fb1e9a4974972820724fa0c8c33d9460a41f1ea42a387f51fa3477c42c4f4d96521deca4e920e89db0cb481a877b105a0f3c614927d1bda0c8c90980e915ee13b404987cb293e25b458844ed947a2e1c4388e4f25321b349f5442fa06a0cb42768ded085e2cc48a89441002910be81a832d1bea13b47a68af71bda25e49d4877b1fa24aec5e78323002a03a4110927b091610bc57380e313b910be2178f31162110be81a832d294e136c21793a7930249f27e8cad515ee37b44bc832d16360ec48be8fd10ab648e41f58d47247a2b9a9ced0fd06093f4660e8b109e9b2ca4909901122f638841e78b1119f249f49fc8fd11c0e2b9c2b48d0289db40d45948b2309da484c1d883cf21d6381a276cb23065a40d458d8ad514ba2bdc23a822d15ce447c6a380e303ba0e5c87e8bb5086a4b7493e856f117e13b4598422d96462b549d3822d1e99039e84b888f17d62b546798e9b1646039c5738cf328ce2bdc9fb8cde832b2c546b28875111a4cac0ca939c977f33cca338af3177e2c32a54c56f0b614af695e8a70a94f224c89d840f081a06eca52c2c500dd527e8ba8870a883527c8a98b1b165220bc555882d24fa1a5c3508b1115ee15bca5092a529460b2c53c94411851528e2b78d72a9430b446b9549f905e2aac58d8b290f8a20b493e877b07620f3c1e983d126264a94168949f117321f43e288b90ff5527e3a58a5d271e0ccc6b9856f15ee1a8418a80e922d152763a685590ff5526e3e287451e1221f4610cc8d054e35721c7c3b71395) (ReplayFast.packedGroup 6 0x4bb418290251fa106361d894391072003c0d48055254a1c8c48982d108e227cc519818d1c5e08340e58c771c0d072e58b878907624a3c41c882d07a649f400a851f264a0deca14418d962e1e244d58913076220e4952928f02f60f9c416927d026201f4168836506d638bc18a883b06f6072c075818d0bfe17f42138fc488e320e4952891305a20ec494784711c0e20b41e9927d002a147c2758131062a0d941b5818d10761d9c2ff44eb8efa28ac4d189eb0f0a0b4477c8e2f041a08242aa8e9306f60d92238c2d1076221541f3817b207e2ffc844837b0aa906a641c800f00aa4a94391928f051e06a41d883c507a2381c5ff891305a242444fc804f06f640fc24242a597fe2174947867713f2013c7e7890d090906a641c82a50352381a152c2c30f921d345c38839001e0154952877b105a21f48a9882f253249f4332854b054a3bcc3668561022210442b7837122764af463d880d0b6a3d5480c81c925960bb49d88f8f0b5a16bc58b8aa301560f0623880ef27090a9635f88de83530b0c049883900aa4a943bd81a902220a946e783bf2912237c42e92bd11263c1433286810ac2411c93e913b09d6104441a86dd0db206ec92b42a590720a3c3a68b87251e0a9446f83c113f2352c7e7866b24fa252641a8913954e24363be8aa2890b27cc63b43c180ea01e433a8b8110b2509c3d88789162d0a9641c828f00aa4a94947877b1e0a15841e082a513f10f063bd8f050ac220e442a8055254a2ffc24283b710ae19fc93e883512924ae20d4c839001e0a3c3a68b8700aa4a94947877b0352363c7828561078227e4341848591260b0c6fd88590f622a9c0de9232878306a4152d485257a0d1ca5340558ef620e42428bc721d2044402a8e0725d6003c927938f03520a940bd868510ba051c0c5856f0b6649f423580831d120052152d39d1072121487492eb001e50e408880551c0e0c1c94781a9054a4af49d89023078227e41bf930f108219947368c5310b90f0640784710d062ffc7d0804d0782233c48942a5890a43a441c80551c0e003c08881a9273a4a3c92189f925d60cec3bd848521d220e402a8e07001e04440d488931bda06f486c91b921ea005448686650d16217493e83b1054a2602486c1bd1126380437285df0c1a24347e8539d90721dec2428bc721d24bac007811100aa381c14781a9129e199433d927d1bda005486c80830ab614f408f80f6a61f224c1bf80c710823f443069036a49f4bac3a58baea48720e4238924f24854a3e3c38783162d493e98a924f1fa1015602a83cf25d5015624290e9022220e49878665105a49f42b78bc72872003c7c785ad201616bc23580e900aa1d0c744820722ea237c96186131a963bdc94785fd0d6a2f3c7ba84a1257a3ddc11c530f907220b493e8bc710e2454c43d88df0c264a3a874d30f21d24e7475b80ff06554e766f692eaa61f43a48bd92eaa1d343a497552dd86421d0a946c6910d2a0052874c0ff21d1483e4a789f8a1d31dec41c85c50b8243a446f920f07623d341e7869b1c0e2f4c93e528b9bda0052907c341064943a634a86910d8a3c1400a4bc792f2483c0888107178e237c34a85c510721f147038979241e044408387a90e7243a41954bc7a5d620e44bc920f0222041c3e28e070f52462c39c8bc71a6249f2907d20f10721f1470387a91976237a907d20f280e4baa907c8390f8a381c4bc87a9241e1df442d8d7524fa20d455383b1287201349d192bca487372493e4485970e1214051c7c70145484644792ea890b12145c3517da2fa237a242c4852486484419252439e9a4baa908c34125d512169759211090a11ac0748ed1022220e43a6877b1e9a490c86c8563112606d40d086e5100a454c1628e0707ea4e9a921c0e9022220e49f591531c0e08b42d9521181f625e470b520f9bda2ae2651c77d0f0e27cc51989ab19462a9a8ecc87d23b1465e3fe8de70fad45f68be874b1072003ca1c837705962f0c0b6517da5d60b74358800520270d348094faf962a1df458f4e75911e444a6aac34d158113b6a03816c832b32540b6c80f032a2ae427688391c0e0d147d7803324fa3f4458a9097170e05b444c811089db0d146aa419590724e3c8be8e7482db3ebc5c384ed01fe37d486d8d01024e05b46648d43032a33ca8bec34d157113b62f585d90bca17b401984ec9aab3ebc0198d550bd617642f684ec9aab355455c4e7590724e3c7d7803328ae2c548be8e0710ea206c2f585d90bda39d40888c81170d45f658a8839254a3594a1c91e719cd3ebe7d7888f157133a64168c6b806641bc41a88cb800a26a20a8cb170f0a28ac4d1861312da15bc35b817f1f7217f446988cb1eea05441d480f0969f0b14767495599d21dec86c85630ac2224c3fe8df5058a01bc4aa8fd10c9e177ca1581a1206d255658b87850f0628ac4d1814f116625540888563170e20e40078c871bea15840da817b112627ac2b39079257a4fc45a78aa3105e0f1c8918e0718d642b4164908913f12d3e1bb82cb0ae22d3c1765079868e44ec06f9079081d4366449897921b231ca674c77b112633a42478c73196243c607e919c9fef050c95a88369d470f4c8a94ce98ef63fdc658c8930d221a54639c979002a0b0c3fe4c1185a64fba59fc5c10b7a03f46ff40f9891a123c07c499d9072003c0d4c22d11be)) (q (ReplayFast.packedGroup 6 0x3594638928f107220b493e853d022202d63338613016914f63bd805510fa156429e882f122606a446f8839105a49f43098d6510864af42da87cb23b2388c4388fd107e215a494e45b5a60221f41f380551aca20e401a801510e21ea4396820723164a9467394388ab314f498085590aab423400a453d8352237c41c882d24fa184c275854b0cca1ad2275c6650352237c41c882d24fa184c02a8d6518e24a3c3bd929902fe044405ac84104f202d20bfc6a1217502d62b785af0db61adc7ef880d0bfa05fc05a8c8706b6466a242c7851b5643ac7bf893c88e30ceca5344278c3e37521f3c0551f5d0a9630688408353224c0de82a51fa206a43fa81cb206e0b1430683e700aa203c3bd875910821ff48cb8371056e10421f3c2a51fa2224c0d490370bbe38042ad860d03960b14980801510de4f7a0d4c893101e01543bd83e722ea0b0c0d443e78ef6015444981bd0cca0a947e885df101e20e470388590f520f9c37483f5936a3b3a1f3c5df112615842b1855b0eb237d43fe82c5058601bc00a81a128550a9615286650ef620e41f3927d04c2158c2f494951c0e15a430c928f10b221744a78ff30bf6061c296842713f10f9e3328893101e01543bd8839105a4b94347868b1c0e00541618cef0ff90a960de8893101e01543bd88390fea09844168e0725ca0a9403682c5232e1ff491987a9056e244ca3a8b4325490a96130882d1072381c02a8c7107ea1b9437185610ba601bc08893c52402053c2b39315028e22fa130cb87107201546b28c7124fa42dc30c8569216a20342c2815d015e0b9422180cd162e28ac46393d283973b3c81b41a9a5321f342b187590ff9047e2ad91d881ef110c84b834d0ad237d414b80c50b15020e41789a880ab20e402a938f242220e402a938f1d0e0d3497540798bca2f6a02ad2eb00f2237c41c80f70f8a381c3d48055254a20e408f927d1686252203cc83900aa4a9403c808301ee1f1470381b511261ea40bd928f0ef620e45a1885910b6244c33283bd031a1b94402860d058a210476783f51fa249f485a867f02ba27e20c6c1b511261f9c2b08c6481ef020c0bd808f00f220e402a92a50e461dec07b88df11261fec3fe9439001e25542b082c50efa01bc4f98a3302a2381c0e58c7707620edc489912302760dbc13081d90e79054634c8ea281ef020c03c877b107203dc703882d10fa3a8c93e87fb0cca184c76a40f79072063493e86b102a220d407b418d90720154952811f8cd6184c6a58f2308e1020e03c80550ef620e44bc90d90352381c0c68913023e005415281110106267495e8b870ab252746c987ff0812357462542a5823e005403c8c44823f25e43bd807921b2237c41c81a91c0e047c93e82c30ffe08b62a5895c835321f445c8c72831b20e402a92a50ef601e486c88df023e26e493e41519072003a08fc77b00f2436441a8839105a047c70340f790720154952891305a20edc46f872301ed047e41c8055254a244c16883b711be1c8c00780f7a1120a92041c839254a0cc470388df251e08b465d8c691b9e352c4a789651cf222b458b87891f2101e641c8055254a1c8c3bd9439001e06a403c882d023e381c0e580f70cca05445198b17031a25e400a851f07ce020c24288df106a328a0c6c151146620e402a92a52872003c03c882d1c0e072c391817b090a0edc4a44151907201549529439001e01e44168e0703964a3c3be815102f606344fc87b1106a4ae20c6c839105a381c41a8913076e0b441bd903e82a303dc332883900aa4a94a1c800f035201e44168e0703961dec08f928f12f2005428f83e7010627e446f8fcf129103de41c8055254a01e44168e071bf6252203cc0f710721d345c381a900aa4a9493e818d002a13ac03c8e070f8a21f48a9882f293e1a8c48988df022239e40a8407989d606a40c6801502f620e493e800f0e9a2e1c4078055254a1c8c947894f10b237ec489842713f201d403c8c0f0a621ec44d58b170f1238d44578fd125da4af497f82c90d5220ec45e8cb4884f013c30f884102aa17fc2fe84270a5a1d7c26b89f31e8d13ae0d4818d002a05ec41c927d01ee50e40078055254a4a3c33291531c0e19ac33f88df112606d40e589f9290a187c95e884106e20ea61a3840e839742241de82d110b6244c3d981ca831b20e493e80f7031a237c1d486650cd6454c70343a9831a237c41c874d170e49f43098fdf0a3e03dc02a92a51a9611c47039153105e1a84489811102a305441d4877d135511c69478dcf241d06363e3851f107249f407b81a900aa4a949478893293e381c0c6894f10ba0efc4fc861f108205542ff85fd099a15bc7378110831b156c41c927d0cca19ec08890471cde13bc28685d30dbd03de41c81a90ef60ec40c6882f078e381c4bc801510ba1994238877d01ee347431888930ab6411c737880109de0fdc28686e481ef20e400781a9031a20bc02a92a51c0e0f1c00a851f08e225e41d8885d07ce4a3c42d87b30aaa521495e877d0cca1dec08f808311be4754314848f108217140ae80e9062a3e049768fd08107156c041853d01ed11c6a1c8839001e06a40c6882f1c0e0f1c4bc8015076221741f38055254a1c8c51981cb09090f9e41c8055254a1dec6c786811b9e044493e88df091e020a0e5cb1721120a4c40582c903ba1c1c95e8385068e) (ReplayFast.packedGroup 6 0x40ec82d497397b20bb2478c8f12115250619f8a1b1a6a285c04c807500e601c4029804f00a20ddc1658b7f05da2d7c0ee80c5086a3c2482d8a0d172e287a478c77b0596203437f89bb00ea01cc038805312e6013c028837717b22dfc0ee81c91e1228347718b990f16254c4788941112d2f6619a8a02867f0cfc42148f5a80e284a19fc57b0c4618645138a2311ea28dc0198bd9018a17ac19f8b8314550cfe2f58a0313ca0cb41978a1314160a5c5f6833e97b315ec019807500e601c4029804f00a20ddc16582ed05e20cb42f58bd9264607ac50148f591ea280a76ac703209123d630c90032116203c0398071009e0ddc1658335009a0bb49349209019215fc09b880d11b223d40e84ec588ba176c2ce4e9d905a278a20ec41d1e693a6e281850110893a1e1248cbc9cf3187c4204e6b8586224c0de9145082601743634e4b95d22cc4500c619147e26dc4ff80088a5301b4034866088fb107c2fd8f5f09ea280429484491cd611f2711cb310c1a21bc76791f105fe1834a0f4e0f96ba429c76f4dd5837e297c19a8b2e9a672a541998a5e9a531d149724d1d85ca3e02638c3351e5607ac7fc883d28d631c48404cdb84120c5a66ac5d7098a132c24392e4994745548d64ca18de231ce16b880c98e3202c16690610b09315e45188af11b2227c20d8dc2812f4aec04b8324985f3d3478944858f0612122f3c28702e601ba1f2c5e707c93066580861915c52f5e3aa8bd6837f2b0c84b81be979720c47184bc7858e01b47e641bf837e2a545e393f315852f1e5618bcb15ae2f1c589888f222630620dfcbcb178e06fc561811d185e329c5984c1995f22c940198031160d06fe6fa8bc716ee49d425b8751037e20cc4a84bef81c625225e5d33315852f1e5e3888d1d392f1e44685eb17b62f1c53d8b250bd6099452f8b83163a4b7c66d4bc7978e41dc5614bc7911a17ac609826515ae2c9457c8475268e1d446fc4bbf836a3192260ceb9069a06f4209840f23820a0c037817702e61ba414b84c11be92e1e036851b25d12e062f0914e96ef0d14a3c4a3988d637224fcc5dd20e912de1a585e5096e30624d2c7470e31267621e870c92ab0df47f3901892930c040fe8bef05fd244e333867113492436067800726a5237e7258d290ffd22fe3098d3280c301b43d18060917335ec74848778c3e22ba087c5eb1706043a288c06f1d9e1b7c28885968dbb1f348ba46db856e48da087cb77138a043c8528aba821f429436d88bf0dba22e44e28e57105a21dc4178ab50bd6206c2b4856f15661a4c5e585bd252e043c61f859d156122fe2f58757232522e64178c7b0dbb21dc92346dba14a2ae235fc1b500291a8e931871c8c63208c54945b590564f522aad07d0aaa024c047821f27124f042168ef08aab3b1483e453d99d6527a276cd65162a4cac9cf44eb8e1220f421a907e87cf06fc69e8a7e837f17941a28e9b18ae442c6d88875111a35945578abb157a2b0c3d58c51037e2aca185c61900110a7e0bf8e230aa9049e06a927b024d09863488e22845b1a5451c41a98e5e0a7c3954195867a351a07bc0f725d505b6446924681ef20e4088938f1a7a20e4088938f01ee06a45c3816d032906a641c8111212e4e3a0b6c77d107204449c78fd10352223c1f38cdf1e4103de7e8883902224e3c02a803324fa186495e80f71c0e20bc42189a881ef3f4441c8111271e0154019927d0ad2186407b88df045a1d5c5c38b5b02d908b641c8111271e0154019927d0352223c3bd88590f5208b43fd40f7907204449c784ed1fa20154019927d0c3203da0d4c83902224e3c02a81a91c0e09847e8803324fa19ac30c88df09da03de65080f7170d098641c81111a7a4e3a0d4c83902224e3c41789a9107220b493e8111271e223c1f380551156425c0b68fd1170e1df430c8bbf01ee45f495e4111907206a446f830b09d6199408887a90a7a20b443e927d04c221c43098fd107922104489837106ee47e495e453d89d6044429983e7061620e40d488df170e01549478e072656149c33b89f90c52375c7e78841257a244c0ae92ed1e363f42088c4eb0cca01546b283e7061620e40d488df170e0d649478c510e5a1cac088846b08e616d4703853d0a4e19dc42d877d0f1227e46518a331bae3f3c4748c53257a238c0f792ed16f63f422dac82d04c23bec7e844eb87ce0c2c02a8d650b6a20b4275863104c21df43d487cd1fa24e84395817f1df916d61f3830b10722e1c02a8d651c0e521c1f3830b107206a446f8b871a96381c29e80551aca0d6463885b5117d18c618588390352237c40780550ef620b443e927d0c261ad42a586308b6b0f9c18588390352237c5c3885d1b9e0ec40c592a51b220d0476f811089d74a3c63880551aca06a446f8839105a0c2c93e80b50222383c43e880f0ef61ad42a584eb0b6a1f2c318c7590ff514f658b878514560f9c02a8d6518e24a3ca4391e7196624f46d590eb1a620a742378f7f11d23f3c81e430b8a7a20e4703849b0352237c1f380551aca31c494783591a2a18c458b8a2b0f0a36ac65990eb127a19dc14e8f7f114a3f3c4938c5323fa0c2c40646318352237c41c853d1c0e0f9c68a849b18e24a3c3be8789146615640c194710c52056c42045598a4e34542ac867728e222dc31489351db115666a58cd50d7514f60d488df00aa)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x5437281af186a4f52096c9e5105a0a5c1658967025a1f140a48b21074e2e644168b030f961f3400a856915ca03f45e64149825a0f740a489e50f9a45d43e590f100290f7609687c512ce1d6c4f2837710720b2c16e8b9927aa2aec6dc822b8f9a45d43e58ed5002905260968967105a510c4f287cb0f9a00540da887b22ea20b442a8377059608aca258331202a0522115c9e50f9a45d443d836682933d043ad833105da03142ef86e70b361f84306871b01ee2112096c96713ca21ec416885506ee0b2c09681490456527c77983dd17323d0433c944287bb21ec55d83c1858651d21d3c9fd160508ae4f2882d05960f3c55a935715763b245594149825a259c4f2887b029200843fd873d0a7a156c7a140218eb6279443d882d06ee0b743a2874d01ee08ac422808d0c1a186430e861f058221c4a4f869725763a241119263065a0cac5bf919500410b0619f83b1079e0f641ed92692412005412382450262147c5a889d3167105263498ef307b20f6c440916906424642096c9670eb6279443d882d06ee0d4409686931de60524160874501ee08ac422860d0c320e9c1e088010d8e1b941fb83dc8783279477983a70d260a5c1bb82cb05ba156c2b080a1275e4c044098b7f05da03142cf8020874f279414b82dd02a2067c4098bcd00422dfa160c9e50d263bcc43d87fd188a4de400a819f233905264b389e5025a3bcc1d89269048a0924904869310f620b414b833f06ee0b2c0a482c100221fec98083d30ab64dd20a4c9f7135e2c0c5488b211df204c40998e93270a1e0c0a442c193ca04b4779869310f60a5c16e801126020f4c9ba811f0ab60fdc3738b8b0eb238ec37285c70a9249b2096c9670eb6279443d882d052e0cfc1bb82cb025a2e6440686f90df60b049ea8b2107822bc2160c967052e0b2c096880d0dda1d6c4f2887b105a0ddc16e83a70e8a03dc58c8afd25062114176860d0c32031480e8ade825b279443d882d025a0b041d3c7fb0ffa1cf439d855b0ac64de4248801f04490b0614b8745045615bc57a8a4f23022bba115c297160629448c08afc825b21547a089e5105a0ddc165812d0cf22bc42b78afe825b21547a089670eb6279443d829706ee20e416582dd06a20e9c4098b7f05da077406282c110e20ec49349209047e04b480e860d1d9e211498b82af01ee067c38f84570456076c06142c190aa3d0443d91750bbe166c36082c11d9d19e643d867922ea4a6436086c50d9a166c4788e4e8cf321ec4388035023e156c16283f71d9e1b921e0ca8d134e27bc1988b7f05da077438d8753159e0f0433288710762482457f867d0cf2518a1e0c5ad1f3a0f042d7496792ce20ac55e4967852e259c4158b27162e460452c4e2d82a243624b3c29706ee259c0ee8d5f10560b746ed8b2692cf279443d896707a60f4400a9175023e156c3e582c507ee1fec37286e71d9e1d4c38f85499e4a4a1c216854892cf279443d88391c5a4c0496688710f96259c76ac71f0e3621ec0da9423105a1f8c3f093df0dca1b9c2c794249c5b3c244f2887b0d2645d494c85630d821b1438f89e5105a10d44158b0115e62c7c568856f215536e60ee8ddb1abd2d7e14b89af13ee0cfc9349209048e04bc7b349fd95ea3b24590436786820f3c98088710f960d9a4f2cb5f105a0a5c19f837710720b2c84588410ef64fe44fe8e2d1b72266c57d8dd713ca4f4c4638eb916fe0bb40ee8f0915fe2e642bd80589d730b746ed49e5905a27946dcc82d052e0ddc4208e2d10724fe416e8db91bb70cd43344db986ee2ee44cf89e71082187c2bd908b0a0a0cfc1658b7f05da09dc45988af11ee231c62d880d039224345f6cef90eca2fb262dc5f9117a07149554b5f8dfe2d7a5f6ce9306d120761bb8b96852f0a5c40e8b5f96be422a5ecc27722e63b525cbc84516bf20ac07b481d903a20b414bc297037d27964158b0093774dec6c2481d852e20740df810f1072210c2f293f892e71d4443a8c5a903b1d4440e832d21162dfc3bd8972852f0a5c11789bb13ca51fc55c49e5845e0a5c4dd888d0bba29244f2832f1d3229fa4ddc22f208a0a5a4b9c1dd0e35130603d8136852f0a5c01984c112e626ec5af8f49111e44cc5844b5f852e1bfc4b9837710722d7a4ddc97309820a5c1bb883913761bfc5afc831243926ee1bb908b0ef600cc56f87470e3607746af832d111e401a4b9c4c1052e501c01944c1852e20e416e835126a22714019429786ee20e416e835109824e0c7158ab526a22ac442286b1052e262c4e9897289832d7ca0384c113762bf455a936d16bf20e49fc8842937713047e58ab115be1d447a98eb915b90a5e1bb85690c320b2c4dd8b0915720a5c5458343052a37d42f593e91d690a5e1a690971bea295414b832f1b7126ee1bb88450ef61d44697871889830ddc41c84c1134e2b844f78aff2386516442289738efa1e1c3c4833f06ee0b2c7388fd30dde1c0c74992cf1eb6376a260c37705961bac406938309822b6ca2a81eb0b020bc2260c843111e36941bb883905960b741a893f90bf217641b283b1098123c61968db8867f284c19f8a1b11e234f451b48f180a6013c039807500a201c447893232302280a4a0c83101ed23c64789003045e2f641bb88410c1a422c3bd894091e30ddc5dc8a2711e215bc50f833f14360ddc1658973018a) (ReplayFast.packedGroup 6 0x2caa09bc021019e0a5c5978a5f23022c745838d2906ee02c40ee83a7016200a40108297019e2cbc52f8e55067e228c46c88b311ee321c8c08b1d160e34a40d782dd000a1ac41bb82cb1baa0bb40f089ff1f5a3b0c064880d1eee05bc37a8b2b259e2c943c7813702f643620d7c021019e2b0a0a4c64f16d9033e0678297009a2afa096c639206d02ee2ad8e00809b0a5c06789f7016200a419f83772116210413b85050292013493481c5017607ac7b28765016200a484583771082141413b833f190e008416582dd025a20340028ec3058102ee845837710821414058827700520cfc457829713ee0b2c5ec81af01762032026c0b10052422c1bb88410a0a09dc19f80cf0292228c48388c9052e0b2c1db804d17b20ce4176880d0afe01620a4c29706ee20e416582dd06a2053c31481571cda2c3c1b2832d112606f41d892f2819f0ddc16e8841029218a473680cf0cd105260a4822e817702c4845827706ee2104282833f005222cc47b88af11ca228c46c82cb03e2327c96780bb026e01ec0c3824482930b7435880cf0cd205221eec78f1b450e9e645884482930b2c19f80b100520ddc420908b0a0a2f6440682770d620bb42bf8fad074e05244ed40cf8162422c13b837710821414014833f059646048d1833524120bb47368f6507ba15fc06743a78162422c13b837710821414014833f035e21da0b7c0270c5615fc0b788ae84d7048409285e91be9033e2fc8fac81630b2c1bb82f1004e0cfc84588410a0a057c13586ff0162033c4518f6511b22324406876506c60da40c380ad074e04da1eed08b052e0b2c406804d0eca49a2067c2cb06ee0bc4420815f2116357c010829704de3f741b48187015a033c30c813711ae24142778b2f076e0f72277c3771d72357a067c3771abe0b746ed80ce8983224ca3a40cf85960ddc178908b04de0da40568fdd1082057c6af8021052e2cbc1db80cf118a240c1eec04d067102c6165837705e221040af908b067e15fc05883dd04de3f741b481870bf23b021eec0b10afe057c2828027144909ae165837705e221040af802704d615fc05880cf06ee2104845850500420cfc16588c31192234c4518ff904de3f7458e8369077617e409b426b8596422c07b875b06ee0bc46af829705ba09ac6ed8b18874f42dc067426b86ee21040af908b0a0a009c19f82cb1ff23f4c45188b311b2232447b890d259e186413542c18d623eb2135c0c706ee210484582cb0afe03244068137030e49a490484c103a106be1bb88410c3e422c282833f0596316c0d7424584d649a20d7cbd9101904b619f83772116210430f812d27a505be7d1880c82930ddc420860d0596407a096c505067e0ddc165809518b62032050ce4f22e9025637d878517d900864f2882d06ee04b43bd88450c1a00840508095288621ec0d785c70fb6504204ac0a100420ddc096877b108a18344f2887b105a20e416582dd06a2025434991750f9a0f4416182c1100605bc196814882df10348e0816e8293201c3bd82ed018a167c21a87110e122bbc7418afc812b02841bb812d0ef6211430689e510f64c041d39301012902860108377025a1dec422860d13ca20b442a88391e821a4c7159301014202563e586bf01290286416883906ee04b43bd88450142470c71589e510aa00847a086930c1a21ec77980350153156c6f440a193ca21540108f410d2620b441c8377025a1dec4228297138238ac980882b0f8a0914050402186ee04b43bd88450c1a279441688390596052440680210d263bcc0d7882b1c5616d498083d3238602860508e6f208e143c2774021859604b4054880d13ca0ddc3bd88450292183443d882d10720b740108e2b0b6a470c122882b18321bb41ee8c8d0e8a3ac461a86790d2e45d49bf82c304463bc46cf9419183519e643d88711faa156c5b245b58de61bac60c878f07bb2b7c30c8afc80430b2c096880d06a227941bb877b108a0524306887b00420f742da9301074f21c41e983a68b6b21ec41c82dd22ea0f4416082c3100619e420893d7238201bc5a5859f0e2216d2362c6eb15dd19e636781bb186a3592160d17507a214543f986c50d9a0b021eecabb0de61bac55e878f15710b0643d93d700de2d2c2cd4021859604b405489e506ee1dec42281490c1a21ec41c824505821a5c8ba867900421b241ea86c507b91b268ba82c310f620ac16e8745209e51d471d82ed018a167c2cd85190d924f5c037402193ca21ec41582cb025a02a41bb877b108a05240088abd004214f233ccd8507a21d14524918115710b064f282cb025a0ddc3bd8845029202a4122860d10f621c441582c100224c041d342c1876248240ab882d079e2ad44c58abd0c3a0b021d3c0150ab6177c36f424590f6023c0a8949f07b60042054c2cb052e27941bb877b108a0524306887b105a0cfc4fb89af1606270430e861f035e0e9c054808f293e0ec4415926924122c9c124824502663be45a643a796420e9c593880d0f1e1bac58c40a9905a0a5c58189e510f602a4049851f293e20ac1d88b2724d209145af40a993ca21ec14b801514b602a41ea8b650e7621c42a4c6c5293102a642a82970e8a2c6465f80a887bb06bc3f59499265906be43d86931de6171c5e69029282216f42cb819f0ab61fac5b28c3e8293183443d87bf0f8a1f2c3e687db22ea)) (q (ReplayFast.packedGroup 6 0x14e30c8ccc80a3146c690885a8087027450f82370136027c0218a270ce21aea027cda91f8d010e038807300a201d402780530086283411b809d143e026499291ff142e284c11b807100e6014403a804f00a6010c5068dab0cca312204cc099008602745098825147628bc2f481bd1f8e1834449832d01760ec4437840e8177027450982370086224c517885d0cca1fd204ec233146e0264509833314160cd4503832d046e01c4039805100ea013c0298043141a2d74909842f1c1e081c1d881d5086228ec659885d1466199416085d301750266038807300a201d402780530086283404e809901b228ec11d82111416081c50983410652287c5ae90c9140e02545074329846e010c194885d0cca284c2d1867107d2289a194c07100e6014403a804f00a6010c506809d013208dc11d83390e52084450582070762215c1958a13143e0d0467f83288673010c11b88590cca0ce42d18cbb144e284c1f4c8930fea28ba19cc23700e201cc0288075009e014c0218a0d10b60ec404e8099047608445058207143e0cae8cc8a1281b30364503833900e201cc0288075009e014c0218a0d013a026411d821114163cf40ee83e885b70e6c90b40d9813a026416e823b1e7a4ec406c81dd141623e411b82db144e209c511866b25850b6e11b807100e6014403a804f00a6010c50688271052288c507832b143e1e6411b88550086174c07f82db1e4e3a9a195c56f1b921c9c73842db8f32158c3a98c751dda1e5c99d4237947e08dc4118a3a852f0cec1b39175037a46e211bca3f046628dc04e8099052e281c16d83331416284c614887d10be03fc1b380e9040e287c33282371e22077488f8a1a85b70a5c5038a3f00e201cc0288075009e014c0218a0d013a026411d82070422282c42f8a12852f28fc04a882f141d065e2f28eff1a02065c9c542339426223c02190971d4228ba06cc07100e6014403a804f00a6010c506809d01320cbc9e54065889e165a021c04301b228dc0328a07066a406a032c2331476036451b806503ba3cf41998a0b14264d544139433018a038c5118a272272286a119c05100a601c40398075009e010c991806503ba0a5c667932481b301940ee8f3d0e9601940ee809d013208dc103832d0132027c3a0846b0956276450b404385b628dc119806503ba03640214233865a401c4478a128087010c3a3809d013208cc103907d0bb2354450942db85b601940ee8f3c85b71d14032832d066a0ccc5038a0b142607f40fd8ded225625e4637879b0e7650f438c82ff085a035206cc0d900ca0b6c3a487411c2e1ea43e487c5147e35747688a1f146e3674195433fa64e07fa195c32b10b219ec5118835141e216c1d891a3142611c4503432b944e19c496142db8e922ea47598a2706560b6c50f40d9890e287c240874900ca036451b8ba90086289c5c0832b0e7a3bbc0ea871723924edc0ff432b8f521f1465d8a3e81b30364188c5e3229d036650d8487143e159c0328d9d090211ac0ee809d01320c4450381fd03f601bc06c833f046616c410380e906550cfe19682ff0732284a195c481191a50744bc4311890e287c2b3846b00ca077404e8099066a08cc2d8820701d2323446e87a9147e216c1d883110656282a032c05100ea014c039804f00e20a5c9928065140e143c51d8cbf14561d14784871d086a1dec0328a070a1e28ec2568a1708ba286c19f8a0f107a186427344ad8132027c256450f80ca281c2878a37066a014403a805300e6013c03886b3264607ac79e450f8a1e047451d45258e96223c410450f8e96284c47a8a270a1e24b450d450f8c463f7a273c83514450196028805300e201cc03a804f00ca4c8c14b84e714764c9464f837105fa0d1c509406580ca1d14277c0df16d9139e509839b251110c6196833905f901960328a1286730e6c5094297852e026404f882b147e353c23584ab142e121c50f8dc906710f7641985a8874f1e3c74b87bd10621de428584311a9d0a5e412829714760b065138fdf0c260ce214bca3b05820cb4028805300e201cc03a804f0e8a4c8c04c809f0e9628dc19983351426282c50382970bd2177c50b8a1b088612b214bcded037a0e9c3bd874d112643d48dc8df51c02005475a829725f50e9e41f883d06e2065450d8619067320c451142c1813a026411d82070132027c3de874d1fd61d0a14bc7350442088c06a801509ce1de441985a9093201b490c424590b621640c78245052e2ce45118d75143d0a5e4f18d7513bd0916341867f15d507c67db820b184a14c423d41c58a4a1ada0d7c1b50db21f0c91c416f868e451209bc06f1d9e3002067c6f3165502c661a879d25ad02561bb82cb05ba0a5c01080b103ba033c5978a5f1baa00148c082ed163a03140d78095029e3c3c61a816f15d102560d78377059600840678dd505da0a5c5978a5f23022c7405881e11caa0b7400289ff0052077419f8137038a22cc45788f7118e22f44068095108a183430c8ae9121a031482d8af9112627fc01482cb1df23ddc94f8f9c812b02547b241c58be2375417680c51d361874422877b038a2ba48f88584838b375452f816f9d8a37d478481bd0bbe048c75a80e9280504de1bb82cb0042033c6ea82ed018a0a5c5978a5f23022c7416e800501620774583813702de21143158ae90bbe40ba0b7c78307ba) (ReplayFast.packedGroup 6 0x27ec001832d0666272c88f8e2703ba30d46ee89eb199e27ca001c04313ae04b40d689c30ef61c9c4fd8077007600dc001803912d608e411d81dd04e20af447d88e303e610244e58317101232b45a8883d02c220fa204c303035a447c4e341ad938611c44fb8335025a1c9c4fd89d3060601344f7803b006e02544e7823b2046259415d8a05186a0f0c1a09123036e102a096c9d313ae06b420489e711260c0c01c803d094e277c2d885b30ade199409689e2894f275c0d6840913ce0c0c2e384a70d2a2e4a253c9d7035a10244f384e7094e0052273c303009a27bc254c691292d129e02689ef13ae06b420489e713a643644e183030b8e00dc01e8f050a96158425486c10b2e10d425344a98606171c23889f713d61c9c4fd803b006e00f42de84e72066165c306883d04721c1c25344a5a6020052204c9eb06061c9c4fd835913be00dc01e84a9086a270c204860d107a1c1c39491a7138d10267428302835b275c02689ef006e00f43a28f090e3210d436481ad12f21fac204854b09491026181804d13de1d1438c84571e1228144e988130ff61ffc3b2840900de4cc40ff41ad8d92163c181804d13de1d1438c84571e12274c0488eeb10261fac40b89c7035a3c6240bc1dd0e52270a0d6c1ad0f9d204e02689ef0e8a0c0c50289d32276448ca1e89cf0f8a0012364c04d13de1d142c783030e32115c7848a0513a64364364806f0fd6036c8ab47eb83ba07ec4e18729138d1f3e06d813902f11ca6238872913ed1b264e9889306060b141438f0d206d163e181804d13de1d1438c85950b1e1f3c78481dd0d911f3e181847113ee0cb44a484ad895a271a364c6c913851d9623889f703ba01344f787451c7e271c4e18729866a1b22393c9d3060601344f787270e521d947d38889140a1d141cf87979022214c16286568ecb1e6439347318606277c02689ef0e9251a2394c72713a60c0c445864d171a1c9c181804d13de274c502839e8e4f274c181847113ee1c9c4e183350666271c59e89ca8e4f27ac39389c7007600dc81089c28e4f274c1cd91f906051b2601d803704710c0e18189c28d430b146c546839bda19e64bc915e8b6b3674287ce3f22550c0e4ed93c5060627fc23889f7009a27bc2878333066a272c4e389d301fe38842178b5d2426278c049848f04420ec44df8bd313cd143e01d80370472077428789cb0b6a271c81189d3009a27bc86589cf012a1acc4fd45b58a1e272c01b803b0472077402689ef13a60cec16d89fb0b6a38844f145b593b615a430c90b706e22d84182450f806e00ec11c830313fe00e418d8c5d138e07744e78f6b13a50c0e4ed847113ee00ec01b8039105a278c2b489c30d42271c28785b513960ccc33c89d7047207742c28587062e10d422180c505a227ac4e7871f21720c0c3bd8d5313f519e633c89df009a382c4f745b58076270c01b867913be1a844e385b513b601344f786c913ae08e40ee850f105a278c2b48587018a1d3402689ef0e4e27ac34189e7105a278c3e789f3220227ec84d89d28e4f121c7f087490fa61d048b8932c8d9319e44ef89c30d42271c36485b588e227dc2da83cf13a51b264ed850f138620b44f18569009a27bc01d8037047207742c28435088642644f546a1904620bc4fd8021139d1a0e3498b408a1f20b44f186190a1d19e62d193c513b512ae43f829686b300e401e85b312da19c41ac4471809a27bc73a89d286b33a744ff404d88e2277c255804d007600f41ac86f30dd627cc4f5878f0e621ea43a88bbd102e0aac6a68bd717ba1c6438d928713a21de2255c9f7095627fc41589f30de60d622e4c6a1234112ae25589cb0cf20ccc4e144ab88e2277c2e486bf13ce1a0c1d88edf13860cb425546bf8d22467a341c03d127a27cc5e9883113c519e625589c28b93270c23889df09560cb42e48ede8bf3158c3a990428b933d344e944ab809a00ec01b803d0476300c6128731057627cc4f587a90f1e1ff4400875313ae152c25545b5866617e2273c333233e272a026c03b007a139c02689c7007600dc4e185b50d06275c2e481dd03fa19e435f845108b601bc998832d04711afe4e9887d13fe00f474b893d13e519e602689c70d06275c4e98d9d2275172634189d713a601344e386790b9116d602186ff0b6a274c44489fb10fa27fc44989e7007625ac3a98d2913ae278c33586131966352c41e88411dce397a2e4c04d138e274c34189d70e3a116c90c82fd13960cb42e4468393a621f44ff803b006e00f42548c03086a3a5c4f94679a2761e6c6f145c9807600e481383588aff1724631404d809a15fc4ff404d93a600ec01e888913f601344e78c03106627ca2fcd213139516d644789d28aff21f44e9450f904627ea238c4710a1e00e401e85b513ae15fc86789da8b6b00ec01c803d0e5e201c46a457f807600f47fd84e68a1f20b44ff89e70ce23df2273cc2513d512b619a89c288e3278c2b7900a8863270c19989ca87d30b4c7b643578836247448884490efa135a19cc35710b90cae3a683d48653010c78880ed262a21744a7830d20610b062d68aea846f2a6c55590b7153d08ce7288a6e81b3047458140bb96862eac42c409f8e3a10b45b5409d95ee4fdc7af8ae6813718ac72040998086009401b8b528087010c50140758f320e7c65240738c963b92038c5df2019))) (q (q (ReplayFast.packedGroup 6 0xf4c00a8239153e2a8454e866702f908e600180430a3e369424d82d11c5e0c541038d93243e3cb433980ed047222dc49a835900ae056c0e243598086000c45b88c31422033435b858706b108e6106821514ad00260218003105a0ce41b8887d27f2103c20681a703620b0c00a87cb10e219940be82390d6e2b7457d899f00110e3e06a82fe86b32b6c3338adc86734fe411b884127ee08e6021800327f236945828a5d15ee26cc5738239162100f619c803d178a0e5c8fc403d8086000c19c803d025a00ec1a3849b06b20e3c41883bf240e4b446c783e9211215c42048add15ce19c465d86290c4e1ec485484708813010c00190891b1e445c98a856717e61bec37988a51176249c218889e87d34b44903880b17ee0c3456e83e916210c364058671183a0c342d743e98086000c16a82d31016363c16e8bf30c5a0fa41de830d116e2ce42d888c3019a10621f4c04300060b54405880f05ba216c3d990a92766230c2da80cd07d216221dfc3bf08120b4420f8371070a2104555447194223d8a1f4c04300060b5416988bb16720fa420c843d26dd10c6076904a883f4ce4204c00300864244844840915da2c444cf93150632210441e8bb3238d102602180032112424479188b711762ce448d88cf0812265c5278af7221a107c2b68f2f01e6336a20fc585210a107428184488813010c001908921223c8c45b891b222e26542b38bf3199a19c420f84fd065211221dfcad915ba2b9c6e7867104750e3e413833886b3126c413804315f22ba458989b7267a2cc466688411b2e2ecc9ec82790a062d44731893703890ce601e812d006e369419c8b071c96514c414882522562ab45958d9d29422c7219cce31067222246fd885d076220a44a68a9f1536417c55043398006369471893f910ba253c1df8339160a2bdc5738b111fe62fdc89c8c0b02a6284219cc043000608ec56e8afb133e0c2a11dc003129e352c866417d953e2a6c0be8aa0847318d43398fbd0a4500f6449803c8223010c5f98358807b00f419c855d2862143428d864b0c1a17a40de86e700da08ec1a3823902220dc441b8d9d08620e3c3bc853506020314420840888630d1c332803d287a1ea442c8e2288132bdc6638ae6871f1f0c3f181a3082508e61a38239007a0ce42ae81bd0bd21b9c33294310a36192c3068385081e0f1c00a8547293a0bfc0628833071e331c5748ae11b562b8a1c7caf915e236ac57943398bd244ec8fc823b037a3f1c294912a86073afc4c08a9e847708ec62442bb86c60dac0aa818484770d1c345868f002a08e62f481bd0ac639ac7e3412d8086000c01d8347148a08e4549823b057621041b891f9025a20b454a83030cca1a2442c885d129e2a1477483391eb2051c6294359a11e446219cc043000621041bd8a83107a09e41b88983150a3ba466393150632051c0628ea916a20c1442d8b3903ba3cda096ca870606010c11d823915260aec420837123f22a0c2b4898305ba199409685fb0bfa2a5419c940e8607312411d42bb847609c62f481bd269508ee11c823b0c1a482c5ab423b84722a4c4208371068e08e45498a4523f22d5c544800300862a0c4c1830b150e20b454a8f23108244343bd880f27660aea11cc39b068e209c5438b6923f203145419139151200f62f4803c807700ec1998239068e08ec8fc8271150e209c4078333151220b454a93b315062a4c5ab910d10823c8c3bd82bb85fe03142c3858d1dd210d428187190086000c13c898309362a2c7129083151a387c2ac8183218d09c68fc8043000600ec1998a830ad208e4544860f13060d1c1858587152603145b4423b80760ccc11c8a8906e20e6c1cb8a9304762f145dc8a86847700ec199839b152608e41b88b57108108e6449803b066617a401e8a9301422a541a381bd0fea19947e382391a0e103a11cc60d10dd06b607191f9072e455a050c347014104b643f8347037a45d41e8840f06e244ec2ae82a528bd028643f81bd01421fd2088c5e9037a224c7e38e011cd6103c02791751b06068c357404f8ac63804735928c807b06f41a3888b009d00ee01b8347007a08e401d8a5d16d20bf47b780c503ee01bc41381ad025a145428d8a53111650c201dc111006e293411d803b128220f211dc043000629344bd830b14a108e601e834705fe0314088803d006e29341a382fd0402391414081ad106205bc4138a5314ba003c88641ada8aa2944526812d216a161c5298a5d0c1a50ba096ca4d14a2515475e4111807a0d1c17e81fd1b3a44aa01ec037007901363d48b42807b0e6c52e8371149a210401dc60d0c46294c01cc1bd24a100de2f180e323f244ec22c859c800711c44fb8037086200ec181800313a600e401e898d223e06544ef8287178a52a44f1403b806e11c425689f6806f06b401b80030e62277c39389fb13a611c44fb804d13de420c088403780860c0c02689ef000606b44ef8cd70cca1cc439389fb025a279c4e9803b006e25ac6d989e3105a27fc41e883f10ba352c31383711386408c11c8cf1138e07747099217071d06b6096835913cd04b60018303009a27bc2ed914f138600ec01b823b057604b4001872713f6274c23889f7009a27bc088874d0f7a367a096c9c32046271c001872713f60c0c860920a80ef3c34373400388e227dc09689d3060606b44e389c30e4e) (ReplayFast.packedGroup 6 0x2cea47ac0030086349a478c00300864f6a474c043000625c2471c0030086418246ec043281d2316021800327c90bee02182fa8d1b010c34648c38006010c4c448c18086000c4b748bd80864f4a45dc0431ac122de0018caa9167000c730478d80861e32458c043146922be00191aa8b57010c2d548ad8086000c7df48a58086384a337c043000619ba451c0031711228602180031181227e021800324a5226e02180031931225e021800318ed22060218003237d21de00180431d2521a6001906c9043000c02190a8902f010c88c48138006010c65a47f58086000c5a347eb8006010c72147df8006010c6164765800622f2398c04311fd1ca6001804312bd1c9e001804313211b2602180031295196600190568b77010c474458f80863ee22aec003008628a22acc0431439148e0218f7e8a2b000c797450b80063b0a27ec00300863f6a273c00300862862264c04300063aa2263c0431f59131600180431f2112d60018a10839f000c02181ce895b000c7e044a78006010c794400d80060032252c003114111c6001889a88b7000c44f44518006225a218c00300862ce220fc003008622ea20cc043000622da205c00300862292203c003008622c2040c003008602021fdc04311450fa602188b280b7010c02d43e5808622ba1dfc04316a10e360218c8686b3000c516433980862852182c043000622b215fcab712262aca157d32f10b50a2661a8f1884fb1d5c1f2426d84a6015602a883c84a72c6c57393a9245e1c3211cc7790a1a3f3211bc74d28b9040e76785db020508a67678f8c82fb010c0018475192104b6767905a82330474549410d9516042e63e8a808143499454b404f9c3a2aa2026cab9199e2af201bd2b7164900261a38009006e00ee0de85d7009e3f1a01bc03b227604b4004898d006e01341c28d9d06e250849fc8841046e2c145738b2316360b442b48e56807b21f4727403b868e0bf401e806d00763674100403b8012263401b804d0b4604b401d8347003e07ec0eb81d501423d14114810b08d6120c0be81190d560f1c0ce836e821719942eb817d0b82042c0868239098d08a62eb84870b824bec3a180fd10d21aaa0bed1eb02fd02860eb81fb0012175c114803d00d6013400485d70b4604b401d85bf172616f400e846b090e120c08c8015078a0dba01ec04d0012175c050817d04a600f413681b10d560ce4714426d84a600242eb85c1007a094c004804d014205f401b898d0cb2175c1a380fd0d5638a429c8547021a130c182826d00de09f40bc934f08a20302136c347060a0a048a3403d84a600f4004425380120134050817d0bae04b401d834708d6121c23f848304a609b40db806f0b7e042c8d681f7060909b62d1834704da4d3c08c85bf01fa00541e282c30815094e1a386ab0b7606c40d181250816037ca52417d868e094c0bf83d1051206dc03782bf02f90a260bf83d1068e45ba13ecc890401094e2eb82298b7a423412940a18012175c15781b7036201bc05082290b7a094e24184a4845306dc037834702fe0afc1e8817d90fa1032050c1b1009a00242d1812d00760d1c3a68753058a08a4206817d0d56005405083c508d604620bec5d7090602840be8289261108a616287530e9a00ec004898d009a06c40db85d7025a0d1c3f483fb0fbe08a405086650d5614fc0be827d0ef235941ac825321bd0d661688dfb23e220320bec17d0609094e1b7801d0b8108a63ef87530e9a168c2358483023200541c6825304520ae2157c0090bae0d1c1ac847f090612d41368129025603f406f801500de0afc0fb840b082a1fa41574359809a00dc004898d0bae16f41a38665047205fc1e889ac847326b41d8885d1c962c1a026c80f27660d1c0268239227600242eb8037105a0d641f48407002a20d44c685a3025a00eca1082c308160ec420488311c7e17041df80e905a60c52204d14300dd101e2eb869b0b790fa607e869f0b850efe86f81131c0e4cf46cb4359905a00242eb85a3025a00ec1a3880f08d6121c23f92e504da4d3c41a81188473013411c426d81aa46b40924239906a0024a10855f101e4ecc41680090bae168c096803b068e08e4092826d098611ac23f8ca3023109b62af880f276620b41a384350a32116c4188d6505fe0c04a1e81dd0f521c3495c42398abe203c9d9882d0bae168c6ce811908d6132408685c08233010c0018df902320b445a18dfb076e044c8488533000e3ca208ccaa51546343c52341138086000c1688b431bf60edc75f9089212214cc7948081016e02cc47b880d1b320dac1368f5c809b00dc407882d001204b41a381b703624ecc41a823908d6121c23f8483002a0b0c089811901aa4d3c6fc83590abe335428c88310ffe013486f4359a27601bc0fb82fc82270d1c8f181b10012120c00a82c3101e4ecc41a81b70bae0d1c2af83590cca16fc0898cd50a16145c92b435985fe20b41b88407100a37043bd87a910b220fc5984239a766175c11c855f09920ce608985c084730d1c89d82ff0bae05f608585c08143175c2e1810b05fd00f62eb85bc806f209c1cd80090bae26341a388231112514c17f912b0f3e157c4298517006e253436389cd03462e4a01bc5d70362046408584c50b7e120c3554009807a208c01d812d007a00dc416834705ba126c05093f9105e0ce400483b107a2)) (q (ReplayFast.packedGroup 6 0x37342fd85fd0a5a04cc1af8431101a1da421488130dee11c240fcb39037e19ac2b481d9060e188c284c85d0a1221623ecc66b10ba253c68a85fd030e2432284c94f0bf617f40c3852d121907662bd8b39144e2ce40df866b0ad2076431185090b0a10d44f0947b1f09142659c81d90ad2188c6d9877b1a5e26920a9c0ad02a604d2153c9d106dd07663ec8b390c462d4c06c81d9054e06fc59c866b1bf626a442c86231066301c6b891e683b32ce440f87d90c460762153ca811ae22a2a0ecc88f0e9620f44d7877b0f7a3e5c3fd82a70a1208940ec877896a715ec6354b5197f210c240fcb390af61f6440f8a2798d6289a40fc623157235c455747d9967206fc2bd87d90066036433590971c1226a459c881f0c462d3641989ae903f2ce43ec8757037e15ec01980d9169a207c447866b10b21ea45a8877b1b652d468f687fa969b2ce43ec81bf0af600cc06c866b1c1a20cc7c24b4b8dd6338c53f47d9a12e1d3c59c8b4b0fb2313c55947d98e9e2f5c2438fe120e21d043ec9160969752043a78b39108606fc3118ab31c1a20d406c93cf08d62d1e6a789ae96732ce484b8ab696732d1c5658b4b16722c2a5a5ce75156d2d1e9998ab696732bb44218cde947f0dec2644a35823a027651a809c90333e74434425395ce4fe46b8409d9672206404e803320de027441a89a9168e17ac40c8004813b2d1c2f588190bb2477c59c8af7147e2c6c56a8ae7013a337c2358b2320de1d2c94d8d4f04a52d1e5608d5116722b9c51f922f23c2338462c44f3981e13ca59ec8690e192cee2a183270346021a59ccd3d158128fea3d8ac094771a044304a35a12e2b0240cd361021e20b406c8a3527ee2bdc2b788190e9635a251bc48b0289206643a8d55103128d67a58ac0946721d43e28bdb10e216dc5fe4a2b8f364d32511c06f227605d417f48439456210c42a8ce91c61210e15f8a2b037e20b44178bf11352288c6a688430465288e51581bf105a288c5f889ae945734f415f4a298ea23bc2511c82b037e21545e544bd897a168250fc0c9019625024fcc4191321233e3d785588b5f0d1c9ca448995964e94585432f8912369a181c0e116910bc640482cd059e1c340069148852b233c20f427d81fe369457580e90b5e19946248ab481532ad40de8347160a294406c8b0315b62c1c0548a8700122b246fa8443229a064c2e9812b018a16342c4862d100e15ac2b6872916f5064e56d80d916062b242218a51066606f41a3899b15d636948d98d8f0b12183400180c50cca09ac6f480e90ab61584181913b294e3fc404540a9956a06f456d83072372064c5648df5088640448d98aeb1b4a18342c480c504d603a407d85af002a19940544193956a06f456d803b176217a47e38aeb1b4a19943069315028e421442e894f10820d4c48640d9956a064c5148afb143e2bf414a8adb01b229b41a4934904fa2bfc8628ac881b328ac4d4880f01b22c141bb8a51143e2bf45148afb065e3b345434295901e03645828a2b135228a457d8a51143e2bf44fc806314da2a1c1bb832e832728a457d8ab524aa29b45118b05145626a41658a51143e2bf40f58ab506e228a457d8b7f05e20cb40628295032528be4469466865f07ac164832f05d528b691c855b0ac22efc00a4a2b9066288c5148afb143e49f45158a6d156a27e413e8d8c94572c0450f8afd14462c1465f8a5094532ad45138d3d15b5289e40780d9144e2bac5828a1f15fa2ad484b8d7717c1289e9998ab4944b20cc07b4a1f943e223c55a4a1f943e2ad2511c80f01b1287e3a89110943b102c9cd41918126023c66c414b8322052a50dc80b0b6128660d980f502451e5e9fd8796942f4ff438d43a78e8a0e9a39ac5a90ef21cd47474a15873e50b2509cf4f19ae2e9c3a687c724051e5e3cc8889140a1d141cf80750f2d1d562f087551d012846332860b1c61283e02d89209417041486d489da8162272503c5e506962fba408c81109ad280e494838c8d571aaca0449ff81261f2c9b344f3883213ca4fec0890b3527ee049808f271127de17c859e93ab167c22f913a902324442184565a5d220444ea856493e701a49e6828116d927be46383e49293038c19e85cd129127ae58885f115ee4fdc6b489e7805e1f1473349e3a8024862053c3d9014d277e072927093b7039498d806e93b303a475f49d793321c7a4e9cc4512f233ac00a49cf81c205e24e6c829153d272e57b85c71621079e0f3837d1341271e4db89a70f5626aa4e1c27513830584263484d909a2c524dfc77f05f526be07b883c935b2c748838b24932b013c40649918f0a1e0c1c6498d961e2bd48eb8667105a2c0a4c4c75328d125c630185ff0eca18541f2496f9c76296c98f8a9092d746b42df496783f63daa32cc809066623d432c8dd1083d16c696c85b092cb116c20f495f95fe3204564494d894a23624a5cdbd15c11b163628af091bb17f42fd8dfb11b92506228838c865310641c6400380060ca2021c0431ec924de001804318e1249e0218e62923b000c0218c569237000c021948e8617000c021830a890b010c24240678006010c03349138006010c9c245918086000c2c8490d8006010c62949078086000ca3849058006010c64848db8006010c46d424b8006010c12549038006010c9af46a980861aa247fc04300063dda47cc0030086) (ReplayFast.packedGroup 6 0x38fc974452f86a236020e1c1c305a60c4a13bd1410011071e0ae88a4815f20fc13b899b07f623242b381c70a5e1c0c2c4880d015e2d2a0e3c27707d2239c02181f3038e1bec88b452f933620fc13b870707d2010c47381f3038e4fba127c6f708b5073e57f899b01b22c0c5838a5105924224a4480c7012a15ec0f382111a9214bc21888f312e6093c7958cbd039d2d4e57e882d16392d2e2c492bf019929065fb831906511c764bc8c8c86430c845204519a0e61cec3a081fb22c249c428c871c96731ef43ff40db8b2e166c22c80db00dd28cea378f23121908eea37823a93cf178c2ef863190562a3c2e68bab105a512c5428a89258e20b454389e71516440431849e7905a279c54349698c2636cc4b480b4945f187488741198232223c53f411982323a2c53f41199506020c08c44ad9a961ad441e8841095a13fc40b4a27986a26d24f0c7990d661d140fe9294938b397457249bd8e8a3c243e28c2092e725cc30e861913260efa4b9c99b15b618ac1df49198ef61e443cc8b0102d22bf22f6c5ed0c3218b44cd89908bdb264c2f68ada8e27173c389423d94d2484c56c4025804a00a411e47a7837a0cf41c283c31126103a389c4870e9a33047e481050b8114a643d82c30fba527a1e9c1bd07a20f4c00a855b22ea21ec37286e70e26177c294471387a20f4c00a83eb00ba4762294c82d07a20f4c00a855b10f645d437287cb10f214a459183c9154a246404a851b14e6198484f817510560bfc3d383f10e26200a48ccae107a20f4c00a855b10f645d437386e50f960f24552882d15fe20048fd83eb0daa2c8c04a8a73137a42d245cc2c518c9212e1648e4c903f37cc5f446d1899e185c2fd44b3867615842ad8f4d294d10063d48855023a222445c860d109612cc48c8973037a1da43688d8b1b524ca4448930704d20b1419683470682301c20884011c322a341d882c9103d25ce08e88b912321ea442584b3138a25cc1a38a2323f2514a4e2c11d10aa22e448c87a9109612cc3068655265225cc1a382ff018a161ca2c85690f562c024b9c855000a20a4949491990aa0e6c1cf838b1c321944949913f0d7122e648c87ab023a3e6442a88b90ed250cc99493071c320cd42004919a48a222442a930712320e7c03788530ef61e649958d6520f63dbc5394919911221543cf885307360e2c70c9293227e1ae40de86d11dc922e69838855111222e43cf885307360e2c70c822f252522e69228889073e01bc429877b0f324cac6b2907b1ede29d2200c7a910aa06f43688891180e10047728a150ef61e649958d6518f910060de88890f5619446c58da9073e0b141a383410822386454783b1080122462b18fc710f333ec6c5481f90aa271c40f8ae115fe20745b8481f8f562d64547481d900e48842c28587083a10fc50f86fb0dee2c7a368c7a9103a362c3688cfa903b174c2f48769037a04747cc88551112271c3d4881d09e21e7c2b088531a8250bc372837107164b9470c86652526369498382cb066a39c46af82ed1caa0724910930d0df2287a40ec855142a1dec3cc932b1aca50cc70c907b260d1da60de864d0bbe01cc92291350b351d3e5048209022512ce44492e5277212ca026c04d0d8a020c558913110722adc16e8005135220cca068755135d065e3138918809b020c55885e51492065c6868ab903d620ac02641978d8a06fc11789a9155e37d441986c51576020c5588abd23d21bcc3d58a7f18a2065c55946c58d8a17ac2ee888d1d311b1655d85eb0bba29fc524947f1e0e2ae22f6c61f132117ae0418ab08bb3162c172884482db1bb491e408382da28bc0414555836603ec094444d802a156c3489124885307ac79c416d885205b40414429810610a41a2c891068910a60418a65085215ec4e2803315762ae406c8569169510a604185eb17050d162f58d1284cf1d1c2aa4115825e033425288c8821b00ac013858a810710a49b0842910ea0d1404187511881020e08a8267085220b406c844d1aca03dc0868e03010511364158428868b11341a284290bb23432226c44d08522ce4311882f103a26a2226c345085220b406c85691672188c53888751ade11321a2c345022a099c214882d01b215a42f68a8514d61b1467145ed868a04541338843085220b406c8b390bda1d3c01885690c462d6c58a474f8e9e2b3c84b8aba8e9f20b406c85690e9e425c5a58ab88e9f20b406c8569159a3cfc54045ed94e64d8466f8a66868b10a41a2875120262aca1a2c34504ce10a43a8901315750d164218cdf08524d843a89013155d099e214834504ce10a443a87c50e9628cc809887126f6064474843458e9e356a133c42910ea04542148e7b105e1f143a58e75244e22e208ac345022a099c2144509891e4b742e241158ed210a41a285ed0a12207c1b88aaf079e21e4207811517bd207e2148b390c4625cc5cb45098ed217b42848843085215ec40f89732561207e214882d01b22ce43118d708ed310a443a8e988a5b171400f84928a1310a443a8f16885307641838b39037e15ec3118429175e1d2c01980d90ad219ac29680050a1114b659c81bf0af607642148baf0e9600cc06c866b111e0d0c31186b7034e46e4296935d1a0e3e22296c57b03b22ebc3a5803301b250ec65c4429967215ec513898b167206fc31185690cd6207c42e8859129e)))) (q (q (q (ReplayFast.packedGroup 6 0x33f4911872b08e614bc42c885b07f3063c14e88a08793064c536882505530fe45824021832629b41548b0500420fe458042a78ac61d4c3fd402188520a9c57f8021079229441548b051126064c5368095153e0fdc5838871293e4a643668ff087ef46f437990af1a9243ac6d5818f12190a9e01083c907ee0aa45828893032629b43a290d90ff61ff42b082c500de025454f813b054e3c22214c2a9160a008444983c907ee30d40dd84110a522c1c3f687f305861dec0c9883d0c1a1b94332928d1b562bfca18879d20fa1cec9bd94830d450fde1fb8afc87f3025447343f785522c140c98a6d14a2025465f8a9f10662c021e4c2a9160a064c53683c90ac2448c14b43c986e20aa4582819314da0f243bd83f715fa30d41c4829687ef29441548b050152064c53681eb20710f261b882a9160a02a44498021032629b4358899b0ff6200420182c314a2527c5838841012a183454f86e5224620fc332928d09e22bac1e48afd03d63fe47aa82f31a2e1c342c184c6879321744cd87530e8a2b2457f895f1b223e3c61e8475100e15cc0c583390e5d0aa6449802104c60f2457e87991a821d4c3a28ac905520e7c42785611002100c16186e9251a2bac57f86650bbe369464042a98f32224c15483f687930084131889307920fe415486cd0fe610421fcc3c91126064c536887910a61dec3c88b010dda41ec52843c981b22c0c0c98a6d06e20e2c54f8f7914a1098e4498263073e19442b0879f0dca100c40042639126098c1548b490fe636fa154c5611126350450a87f90c09098e449887910a63f545a441cf8ee21dcc37c84f70a56280c26a402181b22c0c0c98a6d12e6064c53682a9160a00842ad808b052d00864498021160e0aa458281cf076248e43bd883d0c1a098c42e42a980422c1c0e783b1055248e443c8b49186e3f52154c3b10ab63d3454382a90ac20e7a154c76915b6064c53682c91116158c56489191a82214c30691cb0e8a2bf42148a5081170f14045402187922a7c411819314da008458241cf839e0aa40c98a6d0ab61fe43f980151a820f1c14b8b0487ef21e45c641cf839e0aa48ba8b8f160d0fc64148b04839f294416283f707e20fe406c8b03032629b44cd86e70dca1b543068ecf160a2b6c3dc8095107a031c54f877b126e0f0c3fd8afd150e1d140e747b987920a5e04a8a9e8327224c3dc80a903262c1c14b8a8714a22e2457f821117162e4c8ba87cd058624125c9c871259a1ea49118b0097170ec41e48e2f153d2e264498193160e0a5c3dc882b0f8a05441e88b89058645d4a4f83f107d60fdc17e86e51aba183464680549713064c583815107a220ac58087c511261ee435888030e9a1d145648afd13871bb44e143d19126156c2b0801522764c041e882c325b5270e57e8cad13362c0407b89af193e270c66741938f72064c5c1c0af150d0ea65d98a408327064c3d48b43153e0e1442d83b1112629445c181b507512e0e3e189791705064e3dc8193120b24140b74b8395fe3524580490586e244ec41f85610ef648e20c9c0d916060c1c449899b058629445bf8b8917062bac0d681931b4a2bf45c58aff12be41ac4824b8b8e8a4d041128c8c97132dfc6fa82c3058a224c2ad8561002a01bc0da907897070b0c5c0d28d22492dfe06c8b03060e00224e1cc7d13851ee6a198b048e0320e44cd8afb27f212b2057c27d015e201c6d28b5d01fe484c1038ded18520ec4583885d0cca17148b2846b0e5e2bfa057c27d15b602bc3dc80af04fa0cec41c860d27f206f42558b07112612cc97b8b8f081d02be054827d15b61c045648d4514a237d416e899b06e22e2441f884115f6183431684ab20222c1c5759315028e02bc25992f705261994520840b10b2337c3c290408e0309f45c0870110de2dfa5c0cda5085e175c2418b3696ff09f456d87010f73161c06290e08e0309f441c860d00724fe213ec33b1c4e09f45c18581a3f2278c1b88b8084fb0cec6a3833b072e3b3c89d81bd01c6177c68485a108b237d2054cb5f0b0202a456d81ad156902a606c8b0301522a1c1998a5081532ad42c0827d015217b66fa9010815315ec6d28aeb04fa2b2455a8581037a2d7c0548afd0e022a7c4cd84ab160e4c546a28bb3028e224c2598b7f0832102c1c6896306f2210441f860d0bda1b943328cdf0f7221625bfcffd129e2bfc332874525ee28ac287427d96be160455a832d22822bac0de857b007209f4306926b04d502a655a88390af616045af84ab112602a2380cb5f0b0203645818a5106662ad43d38a868b032d7c19680d916062bec5288333156a2a1c5bf8b8315b6160441790c9160e38c46918aea8b032dfc57e8b5f01b22c0c5288333150e2e0c56d832d10724fe457d8b890b02110c564883d0e0210f43c380f70f12266c54f8fcf071a22bc0e08ca11b4a420c7074b8986e24b8a5c1cafd156a2bec4cd92ed01c647e488f9261153e44ec0ea84f110be2d745838e311a9643bc6e6894f09892dfe55a8afb16be2dfc1b8913b25c62b6c5c0c0e308be32bc4204b7f96be03645818a5106662a1c55a8afb065a20e417f82fd24ee065406281fb13c62b6c1c7845527c62da670780ff085e484c8bd8e150b8916062c2858d018a4d0c2c04b618dd642bc4834b5f81b22c0c5368973866a2942479d28d233d239e4198a9e8e07) (ReplayFast.packedGroup 6 0x77e14e890c839312d435e41c5905e2c1c1a8883316020fdc528415b929e28ca032c5e300c903661de8f72815f09e4484893512a60e0402b815d02b607143c54085810a2c044158833160e2a7c0e48aff01b22c0c0578a87254e29420e2c58d088607120e4c085160220ac0428b010e46072458280af150e160c58340af839202bc58241c9810a39620ccc0ab08e10216010875b03322bf40428b05135e327c66793f906e207742d7408583322bf401080850dda2bac57d839b03920b6c0ee870b11121dec4118853160e38c43068c1d0d6e0ec40d38bf483932a1c010808515d62bec41481de833307243658199170507260cc8a870042021416e8afb1c660724582827d0e010726042802115f638cc5758d5910b22bfc3d487450f2e1cec6d2846b05810666010808515d62bec0cc8b050392077e54f8c4d218507261f8819994a200840428aeb15f606640e481df03e60c341688d8083e700840428afb15d602a40cb899b0ae207cc54f8385107200841a392ed05fe2b6c9fc926a83e719cc7e7814b1185077e0108afb032e0214575899b1b4a22dc9768a9f1f9e052c1c641c9810a0b4c10486fb03a6203412481f28333021457582dd03ba090c0ef81c9101a06640f9cda525da2a7a0efc2ad0dfe266c0ef81f3116e2382156c78504ea20fa121c2d11ed62a7a0efc1dd00422bec0548197133615c45cc8aff26fa06c6339883d107e18a413a88c283330364010808515d62bec6268b0716060b44528830713da203457f8da503320dc42d74199907e1deca4d414b8f0a3f8a042c02115f6266c0cc808502962b240d88b0501520ab45838d8110fa0b441e28aff0de61ebc5cc8a5119ce32741088b590f5a2e2c5c98317076a199405b841911f2163c12181df03a50f160108afb1f9e0b440548ac90eb61f14758874315fa15cc52882070dda333c656843929420c5c05b8728855b06c45828199060e021416e82ad078a3ac43a287c90e8214646ae84ee878b066457f8d4914a10ab60108afb1b9e065c3ad899b15fa26bc64f8ccf0c5209d41c688a5043f20845a141b181b22c0c0cc8829153e021452883330362430c4288ebe836319946fd90c282972dfc0cc4085843e2c140d88b070042052c3ad808508d624f457f87c9191a2bf493e89af27f21814528421f8296087c1e28a9f03622c1c0cc85a301b22c0c52883330e9d087e0a582c311120e6c95741b190aa430c10f85b70296021423581990eb606c458280210faa32342b989af086a18342cb93f8843f4c040a5c199060e03645818009033211ac0a581b195fe1bcc64e8a5082972b242478e73036202141a3875b043e2bf40a586ed07360bf40ee81f716f61c2c56d88890ef6461210fc1fb267e0bf4625912e8363123469d8df5068e03547c9414b960a441457e408588d60664297848f091a1ce42438737029602145648199060e08946fa802115f60d1c0d880fd269e04a457e85cd15b63bd40b48e35160a1dec2a588890ff5052e06c8b03040e0ab410f82b314a237d41998653153e0b4418b80e9068e035409080c3036e052a329c38506de02fc7a2452f95fe081c235816483332a1c3298207033211ac297816515fd14be19d848f091a0884111916d008230c20ccc75b150e066435186d50a5e20da36ac021150e194c11082db085e33e43e394531d620802351c6a315fd1b2e71c8b068d472a1c07f921318520ec48758b068ca72d7454346058dda37f483d8435234e29b22c1c8e705a20edc054802115f637ec33b857da112225a2b9cafd160203dc6fe452f9afe00844118b0513ca29b455a8823160a14bc4368aeb0cca0f3c5e780e904fa3c4456d452f8f8a457455a452b8316063c788442989323c221c5c4750832435c44f40db8bbe0cf45f7406580ca036a15bc56310f6309a010c021156909163fe86cb0ffd064e2b9880c831b0d0404b40218042064c53686b11336224c0c6877b0fb6068c58282450c1a0adc3728fd5036a377461a897916022bf46b2883f0e162bfc48b8a3121f62704171857d10190ade0108665056e1b7458342b799de00820d1c7db0fba224c3cf8b49073e194c0dd84110dca0adc0d1854700290916682818d831a2b242b180210f5231242f494950cca2164583418d832629b40c68afd048a2c142148aff0dd629440f5838b0c9a2dec56d438b832629b40c68afd14a207ac1228b050a56224c42983710716357c54f452b83262d7a214c19314da0364581897300421ef4580818d048a2c1457e8893032629b4214885306e20e2c54f8edd14a110a64cd860d0c9a362c56d8269088651dc64b889a8793224c6ef8a14848b2bf401087a90d620914583885907922bfc3de89c316010f2642d818f0dd631fc29390af1141091601087c50f7e2bfc2148b00831b0f24580818d160a208c4148b07153e091457f80210f52064c53680d9160633f449e8aeb08d614ac198948b150d14ae2e9948b0b8227645434245832629b44148a9f0936224c01080d916061d14359879712f21c6452881dd066a357c1b888531bda5064615418d87922c0444980210f52064c536899b015210a457f87c50e8a436458381b510b2199404a893f153e0f1c0c686e50dce183441e88410f060dc41bf83bf081e0d042e98a87048a13de164908888531bcc01087a9032629b43588095153e)) (q (ReplayFast.packedGroup 6 0x4722008c0110139179633484ee8bc3182c01045dd904e008214ac4751fda3e843da87b70529175669a845d0bc637cc61a45d18ffe1fec16184b6810746b404145cb86460cec002401980323e622e0c019138916e600c896e8b6f00644c645b180322652027c019009d16be00c8e1a8b3b0064352458380324f0a2bfc019271d15ce00c931c8aaf00648c3455180324472297c0190aad149600c85ee89df006452d44ed80322c3a275c019164d0d3e00c834e897b006454844b780322252253c0191659129600c8ad2888f006457a43f180322b921f0c01914ed0e4e00c8b20869b006458c434b80321d621a4ccf514f90d161e58bcf00090d0e4a788ba84cf00ac4c98ccd132d06262fd86010312346a132ca790c2629ba12ac56f1eea17f20ecc08913fa524c2ce41bf842636bc61285310f75059e4168021043a2ee455089e514dd047625288d0823310f41bc88f0821f11d42d841098c262ada073c82d004219940bf8d2515ed03066b2877114b22c5c83d8a74813b006455f408381a6030a03ccaf723be16b2019cef30b921f3400a401b9f561de200cc01900364b4c00c801b0692030424d80e7023a223c5f5809d19e600cc04188431b4a4b1200dc01b1cea006200dc019003634f4019401b87e201e43588109021e29a400c8f4b003626a4358822f037d043e57080c11b4a2b647238c8082130064407810911560c32084c85500f21ac400d88ca80f30fc4073807915b9039e1a28018818301e406083f1158903069b080c10bea0062060c07901820464073811d013a2ea403c808315b206fc00d89a9189a2b72073c119018200cc0df801b135209947188dfa8183006400d89a90baa350c132800480f334f400c403f90ee013200cc11d013a020c55880c1003221d403c4019803626a400c803f0009030608e809d00320d0a05fc82d0041018e05f8ab28033018c08e809d003217aa031c34b023a02740418db102122ac2026c9710c2217fa00ccb770bca00fc00d84b701c6447c6fa80191f3e12f201fca3501062ac42ee888d10360d2c2238a348037203c03181191066039c00d803f15e2293c1089451094d00fe026888f023a027404180e7007e3a2c570403f807e018c08c811d013a020c1648833018220d47658020818334f4026c03f01ce013451a403f818200fc0738abb021e06fc03188330232292410892e081830d1401fc11d013a020c01f888f01823a2c53440c1823a027400d80e7106620bc6f58d4d174207746b280f70eae1c2c276403f823a02740418a6515622cd455b80e71576006c5598021007e02fe0188aae807f047404e808315622adc41987570bc236cc74080f6803b075c9e4401b80364ccc55c801d1066006c08e809d01ee039c6b284ea803b20cc00d811d013a020c0738063105e359408c932915c2339c526401b8036039c41980630ba20474417809d037e07642dc401b8036007c22b8a071451006e03187550212007401f81f925f2095400d80e700c624c41b7828b1d5d00fe01f85cb00de117c0228b9a807f007441a8021105202740738063105e1d5400d85cb00d237cc44e912101c237d42cd812d02e21aac095834d007e0dbc0eb80bf0ef63aba05fc0e7009a36cc537401da35a172c0738b6f0b82150c3aa84928037172c073801b017e03042bf947c8037059c41a801d003606745b740e780c6099c64a84ef0ef6039c1c983110e8e269438d845f08ae274428d85cb07c20dbc29293970cba40242cd452581ce3254277877b0726099c3a3871b13a2018c18889a508ae146c1f0836f10522f7441a813f0a490f8686983e116c914962e5801d017e2dbca0b86c30b35146e50b907d13f608921c9c4ef10660e4a073c83309de039c1c9c0f71469039e277877b192a099c1888747134a1c6c22f84570bce0a1c0ff91230726285c0738d6689df13bc28cc835004113be08e809d107a047404e874b09de099c309892d156d13be8598266894f20bc186426787e22ac4292909704ce20bc837426780c6046441a8da510662b8c534826715be1bb467143e79562183c55b40458a3601121d7c51b0a1a1de21a1c04d14c9018e41a806281cf05dc1d74063946a018c1a18b9f01cd059e0b3816b1acd039e073830710660f9a031c4a700c620cc01084cf81ee123a253c0e70ea22dda247cdb3156d018e44680e700c61774609844794ca42cc36240e7906620bc08e809d037e020c5718ab10686446c10380e724350fc60418a34878b26a4554430d837e2cba169c4d3099e2502160c3bf19050ab668f83e48327156416781928553442483341f3867a0e8c93b918e822708844ee8be301a9001e5ff82d10226001c25341c5900e1c142c440a987ca238c4638b4a801b003445a408589f6111a03ec2cf08b5008655a808514da07cc58280951b0207cc582808514da00840548095153e215403e894f09ee38c48658a8680fb008457d81f3160a02a40e28aff010a29b41548dd713362c040cb893f00b624e41f488fd07ca23b41df82bd055a05ec03e86771b9e060c42e8a870d76062c2a88a51197e3b4c57e84a10e8a16cc4e98aea855b090c33a84308553021453681f305510a5e33b888510b109f60f5829284870c1442c41f3810a00844118005139907160e28b0510522a7c0e28b05010a208c0108004838b021453681c5052d) (ReplayFast.packedGroup 6 0x13ac1c7839d8f2e0e4a1c7c657073a190c42487ab09da19ac4308f33076212f41628f3a83e307c404e41f3905e0f120f8c04d069a152c31a83c5009e07c425383f109da188c16583e106823e0a0f8c04f078a0b2c1f0834107e213b41cd935505b607cc06281fb071e11540f884470bba196e3078cc68c6b1464414854b07e22f5418584a68a97202c026834d09da13ac5ea86350ce6196c97683e105920b3416784bd219616dc41484a70f0a184c2a546738c6a01341a685190cb70f1402782cb06820f846a380e313a918d631a86430c8214641e2804f21aa0b2c1f04635901601341a6877b0c6a0f1402782cb06820f847138bef1292178c78c84470b6e12943a28c81072518d6306880b09d62f5497683e105920b3416784bd219616dc41484a70f0a152e2a582d30bf514be3a2852e8b9319ac256459188be27dc708454b884e129a026c6ff0afe013429cc829078914be6a4839286c3352425e41c18a121f24675404d8ef613ac3bf87810dfe15fc02681c106c1142634f869b0029044e19e921305662d7407f8d8702250f6e444839b05b64d542ee885302ea196c03690fd16b90f065ad8ed109490d863768b710bb9070627586ed013a0b2c1f0880b17aa22241cd88530a5e177430683c0809b0f6c37f857f09d60fc404e8829078a01340e082cb06c1070637f809d07e215fc27583db009a07041b0d1f907c1070637f857f013a22243bd84eb07b60134429860d07e220a41e285dd0a5e0c343c0877f17aa0d842848bd510520f141ba83e505ba22244298657058a1774275830d0dda07042ee824904071d9440641c189d607042688b6283832f541c683c509d61bfc264836b026604c420c828f040607041698b6286c322243bd88530cae0b143068829078a1774297830d0f021dfc5ea850909de07ac175832d28c21032026c829078a1774297830d0f021dfc2768bd506e20e6c1f082cb009a1ec43b0836906c604bc264404d85960c343c086ed17aa21841dc83bb009a04bc1b085910eed01361b4876704920132284c7b10f661d7c2ff8131025e0ca21edc6ff104615fa1e0c22309a617ea1cac4771ebd088e4068ff305ae21da01fc1a71056208c01f886d07821d04431822301ee454c5604223878221b43bd8fe11de618443a2831522a6088c71f8eeb26cd00fe417882310561dec0d3839507b600fc18ac7d3062a3ac201fc7d3012602fc07b8b1b2752028c1ec8b2913662aac57b87810efe2b54588856f1d06199c01f43db834e0e549d18015067a4aea1ecc87b293d0c562a1853722a60c521cac0a707b621ac43283d9079e208c4159035072a3ac43a28a36807f328416c86351f1e0b4c01f43c1814e1f4c4368508862b1d1471f89fe834f069c53243138de61eb45db42d58ce607d661a8d34831330445cc82d505a606220e9c6fb0df2331c66686d11fe602b436141a7834e29841898a6f07c225fc05f882b105e29d44118a6318f629e41328db322022ee44d78fcf0ef61e0c13c88bd077e2394a4d8a730de62e643b282491b5e084c0e987ad03ea220467a41a7817e0c4c4158a750b9221f41e78a6f104629e41328db3177226bc3bd8371062a1d0453986f3078219940d343c1879e4c048ae80150f52041c00987330b89069e43e83cf0d6a1adc2a581a7253210440bf8015058a45740099483224d0c56537897f14d608cc3f64313862637b443f8313079e17241e08014862716e45308313105e31ea189c0bf105629d4521887f06260ec418a8a6b0ade20345cc8f5114e61d143e2815122a637fca4f8c6d07aa3bc429c85ea862b20ac53a86931de6454c3d4881514e50c4e05f882b06260c545ac820701d229cc3088f51101a15a42b78a69179a29aa2e4c3cf10fa20ac53a897f017e024c3e587e90b92527c3328a6b104629bc53c87ed8ade25a43c18db28fd31f2c8ae47dd87e2111c276860f19991c76043871c8fb703fc59b8b3b1cfd1f563a694908f7f0884a4842b396ba0acc90947b9837218fc37047b58ace236a0f8c01f03e1000616680008313202c0c447739012286a357c6711a4516d62b4923486431d242da431d863a0c820d5c33d035517c62f886ae8cbf17c432f47598be220da330c5f10cc1196e2f8865a89d317c42744021a56a00820a0c1410041139627280208c83190401046458c8a008209ec13d0041190e321802089bf137c010469f8d3e0082347c68f00411a2e34580208d131a24010463f8c7e008231ec63d004118ee31d80208c7318e4010469b8d36008226ec4dd00411aa641880208a27009c48e40518a260142012c025116107c619e8b688017002c0f8400180021aa23abc7e924951d5646082ec89ef0cc427b4495803e285a115c823045505160a284948ea3024c6bd474b90724872129c5f104a51a0e1bc8a3e8a931d3434145398a7215221f7c3ef19ed1d1e44494368e871734510444b8b9a112a3a0c86d1ced04de2ed81368da315a43684739804e287a1abc50306ad1c1619e8e0e8e0317a426146dd8a262e1a36ac02911fd1b2e4458da88d8b00ac47146c3805622ca0c6cf4d03190d9e43e83668d7b21fc9ef46ab867630c2352c7c729391a8e02e90f28ce7178ca2646698e92489232ec5df2855194e03693628c231f14646460b9f622f52302c69521e117d68bf83c48bdf31a45ea45eb885a))) (q (q (ReplayFast.packedGroup 6 0x6d44bc41cb856a01344498387039508667a6889304c60e7c10c87d70ac20f2415883ff06450eb604a84a6849301d40268249105e12ac1d683c48493111c15a8075009a1dec35083e1073612cc89d857f25ee0c34449863b0a2e19ec695824917821fec16187d68d430c3422382b500ea013435083c522461584449818d037a2ec41c986e5094a226431d46a185ba0eb603a8f4d056a013444983510d4206f41a0947523720b1400a83ad01f6374c0d246a191260e7c2b086511bd10ad602680750ef60ad4350857e8d7b3d3420846a18bba199444981bd068237b436591b9251a00542238747064a1a660748d248b2b224c2b187531b3a20143508a14856b013403a82b50e8a1d4c1c9859507961a622cac4a5009a45d4946830d088e165400a90f90d15165687c868e856b01d43bd804d1126151c7a682b50b2a005434cc2c30981151e2ad85470ff516561c988930d321a3c34a943f061a111c153852fa1f2129215ac89321b226ec0da81a1179e365419f871a84931d1412442b185860ad4400424987261d4c098421f8e8a43620ebc2c305622002098cc81094901d609880750a3106262ad868b0dc904d637c81d680eb04c436184eb097a01d4098835107e215a407b87850c32087c18684ef04922f544c888d30a5e0274026877b031243640bd8595088e19ec2fe85fb026a1d8c85f45958c0a43621b1c3bd0831062627584bd06a215a430c8bd503120e4a124c21f061a0274026889300ea0fc427580f7107215a409884bd0ef6053c12483930de60d8c0378561037a16543a9880d094a0b2444c83e1088e0e147f88b808b2b15841c98893061a20143fd82c3287e00542a3854528461c042528899224a111a1b1c14f00da0b1433081bd06c515ce2b18d2c86c7224c9198c65232e28b400a87e126121b92124c14f009a027444980f702621dec3a290d9036a092445c806e8493027402680f70ef61d1486c81b5011e224c7848d2b1b3a357422a942319623aea10fc82f026301d402684eb0ef6013c04e81310afe087c2ab83930de60fc45b880be843f0c3409884a70afe027402783c5097a0134275877b0ae61d1486c817b17aa09241db836b06c6055410f89908ae70f1425e830d076e13ac8758392827b04f42f04131809e0f1425e84eb0ae60d342ee8131076e1652098c7810efe2f5435e836b06c60554098838d1046087c18646bd84921656411830c8ae7027402683c5097a1dec411830d1686208c18687a900321d146a042498ec22d0a0ebc6fb0e7101d604e81d70ef6092403a804d097a06b438f83e109de07747808b7c83af177c0264075809a177c124845f009a224c0eb877b00ea165418686cd023e1af42b980150e2a1f343fe46cd91260b141618ecf00de45d40dd86e28ae7224c08f86bd0ae60054115841110e21b3494c45958b2a0e4c25e84eb1a9213ba2cac4570e8a3c2486c873f1d9e16549cb8df514311cfe86c81b5011e224c37186e91e1a32c43f3915b1aba1cfa03ac04d00ea0922399cec9088d155e3a28e2c80eb117c03a84a722760f848918459812a0f12124c04d0afe1da404e41d7809a1dec2ed81d70afe19342cb8459142a02720ebc2d50099050e6ce8e3f236101362758143061a02fc02683f10ad2075a0f8c249130901360a1830d017e01340f8856f088e0d3441780bf09da208c25386130106155a0f8c4eb03af075c1c986f303e22032041d1a708ae17348d390e50a2e197c84f816b03f6020a32bccf925de3bfa29bc33d269e1c120ebc04d069a050c186877b0cae1d1478486110f8a1c6475887330a6e075a399c9f32905195e026834d02860c343bd82dd007e0c563a28f090c221f1438c81fb234a0894758831526f21ffc0ebc4af1dd5050e026834d0ef6075c32b83e1028607ec78446738e8a506438c4143809a075c32b83e10ef60d340a181fd1e11050e026814307e2075c32b83e10ce61ccc3bd834d10aa1d1438c84350eba1d043a28719188a358c3ac81c10ece1ddc24385eb1856174434f80210bc11dde839932d020e1aaa3b3c745188a1c6425b92e9055617ac7d9475d869a1dec3a28719086a1ccc7d285dc8e833334223473389da188c30785dd094d19ce0a183f109da0e3c33986230d8720a42534673809a0d340eb877b0e8a1c6421a81430b0a0fc232bc4eb03e2050c11783c507e20e3c32b41c19792070460f465789da190c406875d10b1018622a80608c6b419477041d783ae18d41e246438cd614621c7c5690a31075e27581f102860fc41c98e5d0bba050c1f884ed09d6129c3c1839317aa345431188410d0643aa0a1c855009a0d3427684eb013a050c1e281d70726006465d84ef000a111c6a489490979075e3a28a05078a2154287800482870e3c04e804d069a21543bd8635062228143a28f0922460e7409f8c4501163bac09d801d828600744e9413b9e121d149cb81d726fe01bc09d836e828741cc2e8801d811e050c00e836e8ba325e42e8916c827f0c445028745073a04fc3a287191e120c44321926327fe41ca321c0930f8e357439e413fa2463c243a283c313f6125400e836f028604fc4bc938900de3ac429b89f28c6b13ac28c83931b5a13b22a5d0cb09790e7622b8718871f20a404e804d069a0e742ee838f078a07c42758855173215bc8da8446871f0f1404e804d069a) (ReplayFast.packedGroup 6 0x2b7a32ac67b1bf519362b494a083bf063c0ef46338d1216f205cc559086202e448891f28bc7159c42d8147278e077a290c5030a0a3332249c43d12c911b63778738889f199469b442d901a44dc5bd442b80fa0baa0ccc5671f1e3c447568ca10331000e2b38002875b1a3c00a43a58ad214821c8c68528350c8e95f8632860710dc269846d08550566165837502b20bb206ec82301ba0e445328ac3105208bc54b42af80622be203ec2cd00f9098687c8aec826f020473e40dd9046037415783230d4e19343898261060604da191c5c70c9a165c3538829166e1afc070842d09262d241918ca4855f20a441280dd072217741578799194a0dc41d68bfb013a031471e83a514f6040417642af8bba19342ef8597086a0aba1d2cf871f090e8e5338a6b21f229ca157c391105220945328ab9157a1bb48e881eb04ff293c9f08e8283b71c4440f40dd904619341c885df055e221c41480dd0ac61ba40dc81b3169232942f183a51ada09fc143844f17f64c2440080d7147a076a157c391105231ec2dc864d07463d8406280e1169232941b882af05da29ea157c64d07463d840708b49194a20a41c8899906e203144fa882518f616e432a86b305da0aba32ac391105219347b080e1169232946c48e850b72118c32a842d14c2298c4ec8c66874720a44fa8ac3072217742ef864d0746166c32ac829072231ec2dc80c501c22d24652837105d90e8e8688a6a8723208c1c843a185b211c21c8c7a1074619548d486fd07420e445618ab3182e2adc15f8c1d1c1a0ec488f833d21fd0d7616c835d16c6134c2688964906b35d442c866b15d91e8e3d18ab690630afc7c2482d8cce19ac57c41c383861d923d1c66b1f091e860ca80108f3f2f4c8688aec8dfb0e8c1c887a308be275c2cf46d3837a177c039465180722d3ca3a463d831e1b4a124c823165507e640586fc83971d6c03a864d07e219441c981cb069a07e43a68169094907e63ad81cb03f2362c3d08887100a0b1404e41f98c9a158c40741cb83f219441c98d8b0f421acc3a28281050e072c04e41f98ca20e4c6c587a10c9a221c31e86b30e8a34ac0fc82490bd641ca31ec829009e18f432683f10ad21d6c2ce880c8ca31c8c04e839f87261bcc1cf84a5105a00e21cfc8870de619441cf84ef0ed20fc40de882d10a61e7c3f9855b185e0d82416c76907e206f431e86cb0ad20d041a384bd19c60f823cfc6e5105a1ba2328c76907e206f43cf86511dca50bc42385d307c20f1492c8446905b19942e98cdf088d209e42e87b10542206e0a3890c902b0fec4a2480f80ea1fe627584a5069a05a41f847498e92121c83947e981ee443427647e7a2722c423e9c63b04c644ec1628795035e105205ec0bd18691f3635484ea8f9714ec51647c99b6614623b3c5190789178e2f185968e7f174c39f46bd8ba64a3435e896a8ec71a8428c475d8816255c20c8623221a09e4057878b1f9e12d4884473fa51a4f72390c64d0bbe165c22f8a148e074c546c784308db320cc1e246d78cd61aa2361c61903110e267bd80e102590e1e1c383891ef510161b8840519a2210235ec5d31f911a8633586130475179e4178aaa8b23186c2c24061803e50bc0308a148aff0b542e38f710cad12c62b187530e0504de44388530b8e1a9c2cb8173291630fc09b856309624da22a2c5eb1a550ffe4bc8ceb002a156c9cc87fe814b1d144bc8eb119d60294931848b22b10eb63a282d5140a0e7478482870bce01bc09693ff13f6516c163801512f2156c3ff433f802a25e474443238b8e165c116801512f201344e98e8920660acc6c442b5867a37da124c745268a3c2210ccc73115d01a603680690cc105de36b87fc80eb004c04e404d8e8a274a009c075009a004c1f881771d9e0b14260801307e201340bb864d0afe01d4327864b13c60f8425383c308b105de00983f1056a0134449903680270ad4026889300ea004c0bb82190dca156c7a69016843306f40264177809a06f402681771b160b1403a801311260d0420a41cb912620146f386d90d7905de009804d112601d43bd857f02ee09243a290d91e9a06d480b417780260ad402680750ef605dc25285ed09d60e4c37984470432072c449915d136a0c3487c82638c7618fc0374219912615842ad86d91e9a104416287e700de457431f90f90619072e3d48c5082ef0ad4624804c80270ad4026889300ea1dec0bb801328ca15fc2f685630ea6173c40284030dcd004e03a81770af60ad402688930ef6072c10c80130e26274c1e681b5020e1b945e78d95183e158419f8720802708640e58177056a013444980750ef6004c13183cb07d6465a131c1771dc201d2009c893079e21c4019930104564d740094219839605dc02680750ea617b20e5c2b5009a1dec2bf81bd079105de15a804d0396156c97b877b009a0ad40e58091043201d43f4830d088e05dc124839300320c8c13194650afd0c8e2ad88931bce1fec162854500de18ec28b867b0e02337c25242638ea631442524249809a156c449877b0f8e21e43fd87450afd0866275859d0de6087c1c941cb888e072c2b38248839701341f881cb073644ec1cc83970afe192c2c841cb87e2072c1e2804d07c2086432683ac84330f841f881cb078a1dec0268075056a0d9c10c8a15075908667a688930ac2470437282630432)) (q (ReplayFast.packedGroup 6 0xa408085dd06760f040ed882910464d54062882507360ee4301865b0e660ec45e98b1d16562ba40b68ad68e6700a419d82db07362224802840d058a43f232dcb09161a2b740b68aca8c07152401443b98e420ee41ed8af90cb62ba21edcd3122724ca21dccd651612267c5768aa1161a2c2c1dc8b1283b7040401483c105b6076c23e884a878300a41cd91f883b700a408082db109600a419d82db07b61d5c0ed410180520f042ee81010c06111c39988230f2e0c341c993fb0a5d1cce1e085dd0202180c3cc87331a5610d43ee47338202177430183e110520f14165882509d61ccc1c947038b820e4a080c82902020cd60d3887882030f043018335104a00a441485dd0e06208c3cb888515f22cac0808ec916491c0e75c83c10c060cd401488890f3220a438186b30e8a34ac0ee8823086a223c57c8aad06ba2ba2447d13f153a21d454d4703866a209441485dd1046221a19ac825005222243cc88290bba294c5768aa114de483458683350ade2e6458587970d6634ac56e81dd086a0d72301c829104621e438180290782180c446c5cd0ab9180e4118825105217743018887910a2cac0808ae91cba2c92442d13f252634c2381c82500520f04414920d1542208c5898a53133e177458687030f2e1ae458593fb15961bcc5cc85770aea3edc39591bd062611c447c84fd14751c0e414920d0bba2b742b4860317322c2a301c02908fb37b402643c19052208c43c85dd104a11f441183c11d72180c58e8b2b14be040437686bf03d63c0c5744603878217744128823060e180c381487f8dda07ac78146039d7220e489f866b1546261c5238aa71e161bb442c907b0f661ec43af877f17a60bec486880b030e180a43cc00514c511f641485dd104a0c1c411882708fa2c7457c8b2b0202528a413cb09161a2bb490694a288fb20b40028aa7153a15bc413883482a71c840a98b1d15f226dc5898a7b1baa2ba452f8aad0202199c0f5860f06ba331c22180cb019224bc840890308f9054e0a98703800a2a820a9c005153a054c54d43c1904a0f841a6859d09da17743818029104a004c277887910fe0fc43078569078121fe01480ff1dc245ec633487999ba0e4a381c5390bba3a9422341538cf6183c868946f129e054c5198bf90e0521de5478dfb154d21d63388ed71ebd21c61a685830e110e7e014839f09d521b65848a8b13722a8a435ca8f17322a32265c5db099521461a381b701be04aa427c4570281212e159935d16b920467a680968fb7168c3d1cb430edb0edc003455d86821f6c77044d1859619ec73885710e4e395436886fb0aba0efc43b84d10eda13f41b54331866219ec1db82c9182215c439386d110c2511428988c30f620dcc48943239256202416c947308e210f41918ccc8ee729a42b38a6a8e0f1dec3838cd310a51c862b48de08a2703b44c041db8f7e3912038c0290e42177c0ed8070887715a42c385851e561dcc21d85128ee715a4795858708b60b4c46b8dc28cdb054c795894c830319b40c086b681e7233421880f31095093e771824f1019071639c81c505dd1a1e5868a8916162e7455046218de61dca014c8230051106e30781138cd615a4a378813022616142fd894f1b6e106c408411d8f7a3232078c11d01e10f9e2998a1c85cf1bac68a9477101a14542184029904a00a2089c6210d0d037656e93291a6100a656185dd05ce1e6408980dd156200a430785690b0a39243d141538ad2054a173c3e7158500ae0158a310dda51dc17347a18f420acc28442e78a16203416786c50b120b9c8e8400b8ada15ac1c687291246142c5bd800a8ee720343b990bf1822233a279c6ed0f0221420a9c58702a63fca1f3c5dd109e044c06e894f15622adc55e8ab907ce1b4474a86b528de13ca433c60f1d2a219a432c94f0ace051c798880d121a218e16c88ba90a307a4385484f822642842ee47a196ba03fc10392a10b8900ae64b87a08053044c55b40278056009c01490e312fd2126305897e81d703ac20c411382260272421c99d11d1044e412811286730c4c379856908ea0c0c66f81650cfa0ce241bcc9714623c3c285838c903f0b3c36291370e19044e0898ac28faf1dec5a48709029e1b1235fc1eb0ad21bb46b982cd059e28c438687270d89044e08988290bba0374558856900221f5c55d8abd0d7e2a5c9788a648d7f177435f8753155e43e455987a58ba61e9235fc7990d7d1f5e414879901ba1acc3a289e107fe177471e8ab1157a2a5c3eb860515651f5e5328d2b086a077433d85691ce216246af86d106e604d21aecccd0c1a40b442941138022044c2ee8829152e2aec55e80dd156215a455c898b1aca0ee455987ab0ad2262c1ae8665233d0ee63d5867b06bb2034650886107720eec1ae47a5a4260cf43ed47a194620e32393c5690c364d62388caf30cf64c322d6c77b16921c2c384814f0e4d109634587d68227037441485dd0b5a00442128829022516b65588abd1572299454b8569059635ca212c5dd105203744c58ab1157a2ae454b8ab3149219ec2d6835f87760ee437685691ae60b5c16c835f0c063fcc212835d0ebe134c30d87290e1516b655c8a4901ba2ac454b867b0dda15a46b982d9192e21842d687a908d6385c557844306062dec2c887288dfb1ea41538c068d7f1e9494a46178c2e1ce2353cae30dda) (ReplayFast.packedGroup 6 0x186014810101d620a413f8c7b0f3216542ee8825104601841e08755066229645268e5d14ad0cc6075802902021e642ca83c1111620a441181bd28ca362c16284111b060ec42ee88250662174c39f86c70d8216fc07484bf150615a443543c18ce630ac6954061820200a40de80eb105209fc63d87990b2a1774412882300c2285477285d30e420e943aa886b06620ee652c8b9d14ad0cc601485dd0e4220944358823066226ac5958af3163e100447a43318e422e641818af1164a269c19843a58e8a146a1aec101005203ac3cc8a150ac2222c42987451e0a20149468403079109fe075810100521e642ca8df50bba222c4148825037a0d048088ded23721b2c390801507921d1c2a38665064a1d14074827f261a4ab469282cb17322bc213fc5dd074609fa075c10101d650cc014430395d22a0c6a48ae081d700a40808769104a03ac2ce85dd07e20f842b48e710a7103ae07585dc84931bb4a3b88371ce103ae0758303049250d2181c0eb28910926075888304921afc13fc1a714f503ae13f80eb14aa29645218a4d0dda4fd2075c27f060e16e41818a71162e4dc456f80eb288d068e0458015036a103a075c9a30202352458a81a3159a2dc437d86f9076e0ee43938e55087e30545048ebf07ca0e3410680eb08b5068e2f481a2860720a413f83070b7231ec1818ae314ea2a9c0f5856928ee39c41d28e5508da0bba181c30718f6040401481bd0b720c0c35f8a9b1a920d74570435f83d61bb4279870d1abe0bbc220837513de01620d1c029037a222c01c85630e9a22446c581a31f350d760f58d730e42174ca1082ef1d7e37d4602430394d21934531427f820200a40de830314aa29645228a43149a1bb41a086cb007237d48088b7104fe0b3c2d688468607040401481bd0606268c5388b1715162b7c1a085690d9600e46fa901115de1344a2343039052040401481bd11160c0c5718a75151e2a9c75c81eb06820b2c36580391bea2b44808844316e23c741ae877b0d590c0e0808029037a222c181832d0b723ae48dc86cb14d2298c01c856914ce110c2c88df1088600a40808039037a222c16b82d91bda00542ad86e50a7e1bb401484f3192e1c343eb8729142a105c5d14303860604021acc34100750c0e3768029037a222c18181eb0d7e1c343858a8315360d0416586cb0e0d0c0e3768029037a29845348a63068215a464b86cb1ae600e416c8df514ce40442218b7b14d61614181861b0e51054e33d835f21a1040608083c102a50cd60f182348203208c014888902a60e6c19a879910a6040441488250bba0d645898a9515d22cac556856905a22e6459286b30e8a19cc69581fb185641cc3a4846b105a3d7c57c4359866a04040a98829104a17741ac87570cd637ec43b89870c2d1d5e014888907361e64429882509f61acc3a281fd145644aa1acc02911120e6c3cc88530c1a20942ee8a89151e2a0c2b48d310b0a1eac21a8d2b15190cd60808829104a177419a8b1d152a2ba4595864d15590cd619a84d306b219ac5e98dfb10ee12e44c383da86b32b74586864d15410cd65448a8f15162a0c335860f0ad234c4729946f0f62208449a886682a7208c4128359066a0c340a984ed020212f42758029105217743cb83c50cd63ccc1c94153904a0cd40a983f107c2040425e82c909da1e642ee860f0ad21c0c6978d2a8e071c0c2754755a49a29ea19ac10106b220940148829066a208c3cb84fb27f631ec2ee85b910f222144db8a9514be39a45568b2515ae1cce5cc85770aea3a1c238831311022d6227dca5315122c345898d4916150cd64148335104613ea32dcaa717322a9227dc65b09f60d6441287991052040463d85dd110e34ac21a8a9514be2ba459583b91559196e27d88290bba2094080866b227e21dc424861787b62a6a27dc359104a1e64414810118f617745298a8914de2b745868aa10ad22e645858d2b086a0ee62b48c111df216242c28e550c2d0d66080882918f61774412882309a60d64413887907722be4a518e6886b304040a988230bba20a4269835910f1134e4368b1c86b316e44148c7b06b2177441288230772297c43f8e68877331ec2dc88390cd644fc43b88491e161bb48e883b90e150d664128b0914a629bc43f8b0c82a7054c2ee402ba6b600aa16dce9f03d651aa0edc6750f6221620b6cd651099054e411816d03b61c840148889020216e441684d3163a2be44db8a9514f62ba416d82c90c1e1e446668755198e054c5b98443211e3e741a8835889a7134c0b641db83b605b441184fb15d20b6c307856921064b7c2c244fb82da208c269c101000a2094269841b15c5134e2dc884910720f6c5348adf149a2a0c35382c9262226fc83d43db8cd621643d8894f17a6183c2b4913914663fcc2fd946f182202b4269896483b704042dc882302da076c3ad883918aa0f6c58e8a9514f6297c5748b2505921c9c1d28cdd222a1e321edc1010b723154411816d03b61d6c41c866b083600145348adf1506252c988870b0e1a0b241dcc4fb05f5076e0ed82db963a2cac53d8a5f0d7e2ba20edc029080234c20b6cb0914a629bc56e86bf1cc9040608080290676208c1e09355018a0b6c412839b111217740ed816d0f3207f4429860d1446367428b8d2b07720f6c301caf9198e2ba21dccaed16162c4c87c8aca82db))))) (q (q (q (q (ReplayFast.packedGroup 6 0x111c1acc689233d07b601483930dd6129c5ea83590ada15ac20b8b7b03ca116c21081ed089218ac1f244218c5a163220bc029094e0d642b58d790f121e1ca3b873886b31bac21642e18dd60fc4405842c85bf20bc26841f3859607ca082c10100920e4c1f883e1069a0d6419685b905be395c2b38569088e173c1168633079211fc2418105002a3fd41e5809c85bf0e4c01482df059e0b3437583f1094e1c3417086c50f1222b2170c02910160b84253862d0b0d0d66024810107e20e4c1f0834d082e0d6421044498ada1b142c64421813a395c2b4868918910d661a683e1082e0274164835909790dfe1bf8e8c882f00a4223856707261bac0ff84a684cf24f465990eb053a15620ffd477101a3fe4063881e809301240ff8ade84b33ae453441ff80521ac44c98a6903fe2b9a0e5c68510ba062c6c8416d9fa6149c7fc8917012a19ec21390d1071a241c3f5845108423312024c029009202fc0d3882b02da2c6c30c80f7108a0ddc4178aa282db0124415816d01ee04040e5403380661b1c00a41cb834e02fc30c81cb0e4e240a0e5c82b034e02fc58f86bf14ad064e30c8267061505b60148049105604046b280bf0ad2069c079ce710bcd012601481010d62072c02489a316362c7458a8193012a2a8c07985a30616174c3448e7f15160364a448ab900ce224c0de912507621b8c2b0816d0c7e098c8918ddd04b20b14993828c81e72b3458a8aef24021d6c55c802913462c6c2b38f5708ea06f4449814701e6351404a8aa3018e3ae452a895502fa010c2368a8b107a20fc1478341082e0dc40d140f3835203ca0c9c1010396012458e819315de00a458d89a306161a246248ab8832700a424d8b1b162a268c2b380c703261bd437b8eb90632255402d8739124211242c441938052159c58d8147012a2c547ab89a301e61edc2f1872c81e7159c40682cf059a4f1c0c988bb219d01263588101039603cc2ca80490dd631541988eb928ed01264d38acf0886012440386f10dde3ab48a68ff90e71165601486b113662b549178b230dd601222c8c1bd237223ca024cb7b03d60794216891b0a16015c4538935009242f2079c101039616440798eb90bba3ae4080947718aa3fe4063824914ae1bac48b90af071a241c2859489101a4f8452490cb148903ce0148b31164600a437589b30b463ae4a3b90af0b2a20342b4856d0a2a1a247dd8a93291203ca2cac02905960b245558a9321962b022c8c1cb1d7204042ca85908bbb26dc59286eb0b5b51dc1984595a8ee31541248a570dd60cc22c8c02902022c8c3758af707da2cc40e5880d20aa051c01486eb1366297494d88428a8f173c2b184650dd21b3c94643319ff2031c222838d0a16207c40641cb8052040453c897f14f60cc40e545239066298a0e5c02914e229cc53c8527122e4c644bf80f71c3226bc5bc883f10b62164395862d04ea148a080c0290202129c1f083f1039602fc415882f0c32146e03a84d19a320f120e5c10107e20f840e594210b0613442dc84bd059213bc0149421094a0f841a684a70a36148429cc5690d511486290897d101a1bc437785388a370d341f081eb0b3a24ba268cdf5202202720e5c10107e2111c1f081cb0b0613442dc84bd059213bc0148583094a0fc42b3834d094e25f428d86f10dde148429cc09b0e7114863c48eda8a3700a4252834d07e2159c2538b5b178620ec43844d18052111c2b384a7013a40946fa8567112606f41a091b9024203ec00a8585082f183436141cb83960404223839f0619072e080859d07e20f840e5880e85cb0b9441f41cb888e159c0e58ce30979072e22385671ce20f1404e889300720d040c683c30d461a92080c0290202069c41781cb15ce100e04a8a9a839704040d3882f105602fc2b481cb00524ea47388aaa8397069c41781cb074b025455141cb834e072c41583a486570254937880c839721ec3e2882b0e9a17a42b1832b10061fec8ba828518861b7a080c02902022b9c534839b012a072a124c1eb28ee3fe4063908728da0e343628b3c8203092475c81010806508425f809506ba092475c84032842040425f8095082e50846fa883320222a64785821d280912fe0148b1b15aa48bca3b802914ba4a6c4be8edb16f63ce486e90190a0a09e439c446d828e290213ec4f704fa2912201c4030202317c198441788021aa2201c02915ee00a408082491d722cc40148b1b13661d6c52e929b073e2b544be8b7b1e3e032c7aa852104f21e321cfc7bd0d5228e470b4249805229e44bf83310203040475c824901ee0e7c4d1908b15460c2c28c439f82023ae41cf824888032124185439f873e0e92124c02904922ca21e4c6890b7d09260148b1b1366297412486bf0a322aaa1d2c0f726e64ddc356439f935e183401c8abd197e2922080c02914f204044d78a670c1a00e4532439b80522b9c07b8adf0d4e41ec526435d90662a8a198c30b0d5109fe3448b4083ff231404a8ae3039720cc54d4101805229c453c80f71ea231f2075c029158101c60148b31163a297c65f8b2a80c314645514029805201841cd810101d61e649c8942e80c304040758071020200a4075882510461e642ca806109d60c341cf81cb0d661d14922835d27fe07fa030c0eb020200a43cc85950bba20a4412827f18f6018454d85690cb619cc1d283c106b9) (ReplayFast.packedGroup 6 0x140427a84410bf62b5433d908315ed09660148373049b20cc555415f805205744d983e9071a23dc4878451070602b48d1836b10b60a6c126404781a200942bd804702be1c8c01387890f0e109c1f488fd11de292400084f70435057e0148ac1008f034439180250af6057c013804701ee025413e825904371e24213878707d223f415e83e511de0efc3be81eb000208d44d09489041220ec21887650cfe204a023c029004e1c8c94d8a9305925224023800516220bec335877f0a06141440988070e19011e0148a93187626840ae8279291213dc52e8723008e1dfc594889710661fda0afc30701a21c8c012857b004e057c21380f70f121e1c04a83e911de23f412c800183d60a4c15e82350002086a12cc833148d057e0148027060e4a6c0af8259000a2c44335815b17a509660148a5d0ef61c8c12e826515aa37d412c80470f02012c829425980520b9c17982ef02aa202c12c85fc85cf03142ef8eb484cb224c3a680390ac63e6c767425d8052224c3bd877f0a0613e4594870d0f7a201c02485fb1bea096633d9052808f00a42bd878d07d20f9437688fd0e1a0a4421a804704b22b5486e807d05f60d7c40642598e9a158c265415f80524a6c013850502be00145888aab05f619ac6988bd310160b3c4a7825910662ca212cc66b03b61d7c3f5415f8052057c282860d0af61ac401c8ad521ba18dc12c894304f210aa0afc15f02c20bca12cc8150c6d0346068825904ba001428c8a6284bb00a453c8a71107e20f44bf80250af61ac413986a91ea109660148a79040b1aa407b41c5876e42442be40d194ca00a45388a43038a298453d897f14f21c8c01280d1107a20fc30682650c3a187c01c8a6704b229ac2e382e704d209d487784f319e208143878a6314ea081c12e84350f7a462406b85a085cf1d3c45240d1805229c452181c514c229ec4bf8a79004a03dc3be87890f0e034442082e7000a29bc40b832b8cd6352a173c0290f7a1dec4bf8a790e46224c0248a6700960b9c1bd852285cf1d3c40b40d18052290c530897f14f21c8c2bd860d1076099430f803907ca299c463804b01a21d3c419948c838b071453242e5809620846ba41ff8ac61d3446f41c5805229ec53c81c514de21e43e48029144a29e20e2c029148629c453c8723004a07fc41e883f0c1a00e46fa81c505b7224c1a081bd0bbe46e40c48555002909ce0b0870b19da09d426341c58052299c0b0897f14f218740e28259809643446ba84f30f621324452424f858600520ffc029112629c453c87230ef603dc3be87bd0092299c6fa81c500961aa20f6c021034907168088a6a809715bc8688d75028e42b415081368093158c3a687fa805715a41274025804a02740148025094e0fc402484ed0c460f840f6802b004a0e4c024830d009616e418383f107c207fc01484a709da16dc22385671eae3d2442e894f103500ae02585b9004a0fc4024802b0b060962015c0290092009418684a700560fc2025c025013a00a401284a707e201242768623069a012c25281c51ae202fa0e2c049004a0fc4025858307c2096425e802907e2129c16484a50b060d3427785210a72071212cc02909da129c1f08be1088e09260ff830c809700941f88049009507fe865822f0789012e014804b0726129c27683e1069a13bc37586231fb207ac497880b059a0b3c06386c50b09012e01484a709da188c1f0804b03db20ac417851a838b00a43f484a6809700a418684a7005713b431189af21060e7c2234025805629a475c802b14d22b7c0248add004a2b141cd875b10562ba40148ae714d23fe46eb8993174a0efc4ad83e5149a4c4414990dd098a01f414b946f05d620ec66e402b80560714024802b004a3ae4025409ba1962a82015c0290092026c58d91d3161200ac538409b80920094025809b0092009425f804a800700a45888b311b9e26cc8ef800315ed012e0148a7914de299c311910d08862d6c3c38841100e15b42b58b7b0b1a05743948a42804b00940258258838b3ae4538404b8092009475c81ec804b00940248add15be126c0148ae714d2375c5d289931ff20efc47d83e511522934988804b05210096014804903da009458d91d3161200ae7a48b4d15450096024802503da026c0754025809207b401281c5017e20ac2b48d65101a02fc415882f005507160e2809b9ff207fc965809b0b5907fe404880b03fd071601489b316622c8c58886eb28ee149c0e282e7101a445433b818328de142c7f786250719071601482cb0592105c55580cba1962a4a012c04903da009405f882b105e15a4015832b005235cc594402b80520b2c9068aab227203dc17240258056009204dc8070de2026a012c049259607b424d80250196420c07b82490841032e7fc947706620b6c04dc6ef01360712012c02925962c4452e929b28ee34fc175892f28d651b406586ef1ca621a401282730e7100ae02481ed082e420c0154421a21a294a015c0291016202401381ff162200ac594441780520b24405880903fe2cc48ef8b1115ee0b8642e931510c907b60148a7914de44340148a790c46069c53d8f23108229c43c4877d01ee51bc4bf86af14d6420c5398527120e10647e780ae820b224c2c8410185960b242a583c4809301241a6810107261bac1f883e1020a12942c182e103da16e440685670ad2)) (q (ReplayFast.packedGroup 6 0xa142bc8833042e03dc61290fb0846127423d42858aea184c26b85fe80fb202c03e4275804a01dc0138c550dd6079404a8917215e149c11a8dd716c219dc0c18dcf10ba062c126880d050a21741d8851904e90a1630987d884eb3b8463d424d9b56217451986bb0c260b046c886a915e508d604a857b118a0af455042338dd642bc48b8a6f03ca08cc5358d4b16c207ae02d81830396396a04cc07714de00040138c5500f202647e78629169a298a04cca6f14f61bac0f28b610cee373442c8a6310664cba000c079004e2c94012857b004e01dc5398b0b046a269c5d28ff91bae0efc4ad88fb11d6295c40381eb197e0004148907b13420a4c14b809910763c8a11ac02700ee29cc58589a7012a2e946eb8ff9154a0efc4ad85190cd6440430982971025080e0a384ba810b27a4612407980522cc40138b2300ee149c3758a7913664a6c9c9800516aa4eb428182fb10160b34167808500522cc44d98af700f2051c2ac407780ee009c0d38235105603dc101809519ba20bc523423580520a8403b4203805220ac58f8b23197e295a0f2c789107e09d438541af8182063e1bd8e78818343bc37590af122e241c2648022815b1a2481b4077846a030403b8027004a02b45618b2514be07ac66e877b176a421c04a8aad1ff231543ad857b11261464213818f077e2be447d85c7035e0a441a58ad70436127c1168df8831f07ac3758977210e3fe42b78427101a0e340c78959172a1eea056c077046a03040138025015a02540b6c833152d02b67fc8c550d6215ec44980ad02da1bac8578917050a1f0c126834b04361dec6ee883d16f220fc0a784c703ca0b8c10183e4850b171c7fc817b036a1a5448386e3084e18e210dc8930f861fec3fe855b049d05b604a8833154902b662a80ad0dd642bc04a829b18aa1aa4375856f101a0b3c0b640ad8af6295c0f582930d52086c05642358182148c53d802714e6290c06092a714c208d453280250b8e08b43e1824d0bd909969dc806e849b224c1324235804e29cc53d802514d6299452192a714c208d46fa8a6721f20bca11aca43254e08d4530424b8cca40a211ac89318922e3c328420b90160b640a38559081610c46e4893309b211c2060c077004e1ac4012857b04160302107cb2512ee2a54a0182c904222d64673818b05d608d467887ad1145082e07b8d6520f625ec4628a58818303dc0138a7b14e629d45218e19220e2164060820f041643ec4e4883f16ce216c1aa824a835f151c767864b0f2a0b1412681af18ca1f0a132c547225a09362b183f50a8d06c662480390ca23b3c7a68795058a4c220c7c6eb18a232dc17840778052009c59186eb14ba29e49c98077005229e452e8b2325362ed4281875b049a00a44d981b11caa1e3203bc02916461bac59890af0a4e497442c885b19ce063c8d1890c808f176c3a6856300720994767828b050a200c4bc81b500ed009e023882b0052009c58d8047034e03dc0148b1b105e422c55140f3805203ca013c2ef008e009c05f882b01ee36cc41792b2804f1ac41778047034e00942bd8095004e2314415882f154d0bbe01480470543069c52e80d10bce06c61ba8f7881a320bc01489b310562ca49d493930efe1e041fd88c9034e2974012857b15560b2c738807d80b234fa02fc3b717a22172023c02900be2cc402380d1012a1464556405f80be011c03e851901a2032e04a8a9680fb00a4560805f808e034402f806180522c6c04a806080bf0cc4002804701a201f40658025040a20f430681b10e1e1c2c21a880900bd06c628c8c32819700a4002804701a24a6c06593930d524ea2065c029155626cc3548b290efe0bec042c0290592032a03ec331008e034439180250af60d747fc8205107a20fc0b08085004e06c44e0838d00fa256452781eb197e0a4c14b84c483632e948438a5280fb20fc41e81611ff227041c683e50ce23e3c03e81b10e16206417741b19976307415081e5116e06c40a38730810b20fc41e81611ff2009c0428a4f03d6421c5078d9a810b20fc41e81611ff202143878edb0e1207941718a53100e1bbc5d28c1d1976051c46182a10e6102160b0850113820f94338891f16e602121aec0290662001402380d10e464a6c57b91df10b2253c42e835d2726201c376814717ee04da1aec02913661aa4594877f0f620bec40582c910350cc602380d1004a18e42bd80390662081441e8ff9004e1ac41ae883f1382110435486ac86bb23143548ad0866300a431c80391bea4a6c01488930c7206f416d903703122a4c332868f134237ec00a83711fe22aaa179c63905b50b9e13e8ab2857b20cc586429b90662a7213ec56f0cf635d45fb8147129e04da12cc56f0cf6340c409404781a200940238b1d04b22ae40148b1b13461c8c04a883d15461834309861d0c3e2c2441f803906e20df4566838d04ba2bbc2548893037a3fc439f425d8ade0b9431e90d084b300a458d80f702bf02541ae404781a2011c0148b3114be32fc595809510662ab2023c0d1004a011c0af87230af620f430980951f1623140568a4710662962056c83d0c3e3e2c30e8ff907d223f4477838d077e07ac83d80010526201c4349489187610c4056867f212621620afc029008e034452e929b27261c3c403880927521bb437886ef1a7e40e412e802914ba09640af425d8052) (ReplayFast.packedGroup 6 0x8489185191b661dec09f839d1e1231140458eeb02760072010c001001a078400283110e8a25445238879130e2a646eb81df154e0c1c0cb893f02b60efc47d802125aa2a7483e824310ba253c103818303163f5c6ec86ba80431d1402690650382041c34f8d950b7e3bc40108593018507861d389d11e29077e04a8a7d03c22a9a006c1df1586077c55b800d03be2ac400280eb04062a5a0efc00d00021bfc0ef8b2515d2056458989b7069629ec52f8951018e20f442082791a3a0e3c5958197173246f44c883bf0a16139c47d91ba83bf00140ef8aa1106612da0efc00503ce077c16641e7801a001422e80010dfe188c8868be705d2079c32184ac83cf188c42082790d5e2f9c37f8dd7071e079c57890cb06c5079e31188411a3a375c13c8f2328de1bfc0f382991cba0c12174c6231082443413c8f2328de2f9c0028a47266a298c1fb8dd70086140c88485850b1a201c1748977096911765708a9b149a0fdc6d0438f8eb6010c281838f0b09080e532862310823c8ca378be706a2347455d8833157a499c37987ab1b5a080a201c40302d911260a380c701b24f1c4aa8a4085334434311884104f23c8ca378be7018e34741b183050de61eac875820397320784101890d0ad624a414c8c8e860b2f9c0218a8f2212036425a42939536009c3578a9c85231324875400d801a0274006820f800a0f1427682171066004c3e442039bae065c22441e19bae0a4a006c00d1586003455b8005001a2a5c41980eb0a3219ac3098859157a38644e3946f06090036000800d03c22c940ac8b13136e2be44a8820316561bcc0cb8519016b02d46d942038f1e34d456b80310a3107860068005000207240f08833093907860008005001a072410781e116162b2c130851883c300040e4883322f207845358e19197507860f08d1508ba11bc1fb85ef1b9e4b2432c8af283c3375c4d391dd159e2bc458f8a57129e3bdc49f8243071a0efc1018183031622dc47d86bb0b660784250829088df11741fb8ad115e6072c338829488bb29646ac8a4e841f0004002845d0ea63a5c25b8001000a00343b181c9a5aa261c5528a9d148e216442e894f187a4a4c3c78d351532072c0be890c801b00140068a7b042a29bc5398a63106629d470c81e70de64a12006c5a30af600040e48b2502b22c4c4db8a5f12a2262456b8dd710662cac3798313237a432ca018a95041e0b2464e81e108f62e6423780b70019072600281c9059a057c0efc16300c23454419824d1a92077a0e4c001039220cc25384b796162c341fb8a52894f00040e481e710661bfc30583631a2a127c6e780d90832254c28c8db3117e25746d684ff0f15127e54783f714890d8e6eb8b1f151a0a4e49f819706c60e320f3c30702b614620e4c987154a2a845238dd707ee3454553878f1a6a2a641498a7d1b9e03640f38431077e153c31381c885272a941fb8aa70f1e34d4149914b0cad0a4e18381dd05261aa43098a3317a512760b182e31b5609320adcbd30cd6184c0ad44838296065c1df447f8d52093223dcdb30c2606044fc44518c8a19040374449927e0e320efd0eb1b56077c65944438fca1b82220cecf037a1b4c891806f0cba47144e7442b878606f43698341236d00062208025000210ac221834c815b18e405644438af60f845ea86b1042e2314275444180020f8410b80950db110ae00083e1085613b410b82df817e184c415807505be085a216c8211bca10621b1cdcf060a216442d867506c510ae00084ed085a01d421580010f92085a216c8330857000400283c4805300a42e84069805201a2210c0291fed0076014801c882f00a43f340838052020a1fac0290eb10fb6014866081cf00a407342538052094a1d5c02913950e9601489ea873f00a48f2426d805209b2007c029001d0e6e0148f9e870700a499e437580521d0a1b9c0290c910dae01485b486bf00a4917435d80520fb21a5c02926c90cc60148b5685f700a49d442f380523e52178c02926250bbe01492d085c700a48ef42cd80522d52160c02924b90af60148d68854300a4924429b80524b9a14bc0290fed0a2e01492f4850b00a49204275805226ca126c0291651092e01484b6846b00a454942178052129a10ac02914f105b60148ae682c700a4591415f80522c420acc0291661053e0148ad4825f00a457b40d18052198a04cc029075501f60148b1a80c300a452e402780522aaa000c029004e00045388b1b105e0e92013c02900c2000458d8b1d004e01f49958d65162e03dc42c883d0be61dba03ec02900022c6c0af8a7080c300040308a7080ef092c42c40718c72224c05640018052009c03b8001017e01c45918b0b00f3184c41589ae80e300a4012857b00ee000405f81a71056009c62a80710dd603cc2b78af7162220bc5558079029e18541ba8159025e058c06290b11ec2145c32f4079804a15ec03b8001017e069c415802718aa0344038c0f71b6623145864001804e000455d800100ee009c62a8ac314ca00a456080711bae2ada038cab70dd607945b080950cee36ac0b68abc800301e4000809900fa02540388aac830f374410a89ac80e320cc038407d812a1bac0f2802718aa01dc012857b122e42bc29382351bae2d841f2805b07f619dc0c18dcf118e23b4492893310ba36ac0c58187049a168c13a807d148e))) (q (q (ReplayFast.packedGroup 6 0x2540b1814f21f203240974071804e01c405640cb8d2a173c3734071804e2a940da889300020b5404d86950b8e1b8c30681c080cf077c006802100e2019c065815883db4a9c11a40cb81d6058c0a790f9019604ba033c07100ce1834010800d00021bfc0f6897f14f629cc5318a67107a210403f877b14ca0de41bd8a750086224c3e1900121f229a45358a431d9e4a9c4da8a610d823bfa0f6c0670c1a00840068c09012a183455280ad03833b3c42082c506e2224c0de91450822291c1a083b118f60d22083c027059604bc0b68163260a0932038c00d00020b54010807102b229ec5568fcb15d101c60068001004201c410a802701d60b540b685690596058c3a9801d018f2e641264071801a019c0388a7314ca0004531897f0ea6183400e8a7500ff20f4420837b1ffa1212038c09500022a5c3a9801d0485019e010806700fe01c41d18a7a80e301c406380ef82c604bc87c814e818f025404dcaa5153a43e454c407f80fe299403f80eb00fe0084063821d001a000482d80c50afe31ec176407f80ce008400680010dfe224c03f897f14f608545398a6314ce3ff404d8a69200238dc85b837906f61214021409b8b8e416c2cb8f7118f230fc22f84e9013615fc93c407f80e2019c006807f0197058c01380c99bea01849539011046901fe006802100fe031e04a80ad930e0c2c54d407f912600042e385971ee231e422f801509d201fa04dc78f0f861de412d92a880ff171c44980b1037a0e249f386e9272e09443f087790485019e1018039001901362e7856311263f1c36f81bb251a30d416185728043146401083c50136008628c81e700420034026807f14ca298c000836314ea29ac10a897f0002019c534877302960c6498a8bb3028e29042648ca880ff00043a2807a809b0034010804d01d60034010804d019501ee2e980ac809b01ec000804d025e0d8c013807f02da031c0a7835d0596093413a86b100c215c47388f0f1caa1bec85681070c1a16ac21f80f90b1208d40648ebf141211c4077820d0861041e6638ccd087e04d207cc341037a224c0c48810818f158c4498c4900721a3c31f826312f2289a03fc0010c720c444498745037a40dc058941327ce06243478f0909220754606407b81f201340008363012a100c62f80c7154e485454e893b127e0e34236807b00fe1ecc216885b10b229f41d8866511261d1462481bd068251d483e840f058a520c20287f31e1103e600080678c72224c3a2903701621a3c86c404d80ce009c000804d046a3afc07485d3079101363a28c450d1201347a681c1036a041c6ca81ec815b3ed407c83c880cf0004358827f0d121d1444980ad08060e3c62285a3012a24ec49f80c7175a2a641c683bf233e29f4a44842d09ee20840338c0f10b216ec25184350e7e31b477843a18c7240da1c7c00106c6093404a8aa686c71d141d3878f26d610a2182cdf506a209bc62f8a4b07ee2b44579817d2252127c07481738786224c0de834120a246e4090840f044e05cc66442db912631240de80390d161a3c1318653002909be52683f715c5008628c802103cf29ec038caad012a0562010c1df00e200340f382db004208540b1816d029e04bc1ae8027073e403c7878cdf215a1a1401382751ffa10c40308e55077d0086358802112fe29a45398a6314d61dcc5338bb31ffa0c6423a8f57028e23542038431081611b40e688d912720de40c28553107e128c137843707420da216dc1e700e20034101800105b608540b1835d004e0a64174d2f104990a6644987530ac61e3c00e8573036a1a3c162829885b7224c00087530ac60b6c4bf8a6914e6298c53587731766051c7fe8a4104d2052c1318a75003a06d434786e485b7025490a8aa5130e2a7454d844914fa090c44987530ac61e3c00e871b036a1a3c1e693270533098c37241e7853229940f382998b46003435880010d5208bc14c8a7314c6299c70c8a75059b1bcc395847305990a66000800d045e1aa414c8df520220a82166c85910b63ff41dd88a085331aa4121c095154a291c1fb8aa6845f224c3448465045e18fc61a422f91261a242328573058a098a038c51900e1086e0b1814f025e0b0467e824c80e301c4101ca6503cf032c07540718a3201c40efc3c50137085c04a83e080e30004006807105aa026c0ac8163073e24f423f409b801a01c431c800105aa37d428c809b12fe29cc5358a67148605f416d8a6081370b5404a8aad00431aa404a8aa515322a749498cfd154d00763c7821a801b00740108001001a0274276821703c2004c6d94021803a00143b3401d803a2adc00e8ac3003a03ac350801d01d6007428c80cb14c9007600e815f133e008404d830b15b9026e00e8001001a2c4c010800503c22c344cf815f14de1c8c1888acb084e24fc0cb81b704ba2a2404d8aec836f13dca4488211a2210620cbc991071a187441e4021803a057c53780950a322a8200ec01d04ea056410a8021032e05b43078113045e0f6a0cbc01d02b200843358001001a1d1442c87a9030604bc6da802e83070c446fa8a050e8a31147588eeb13e601bc2e681b701c203e40914021803a001428c8026803b007401086a1027f280457440218a32008209dcae30d5e2bca010c01d000a0004006895110f2261c0f0829308fa077a00ec001001a1d14502831103c2) (ReplayFast.packedGroup 6 0x4d642282168043034c0108001001a26240a7882b049a01cc11a882f004e09d442a81a70c8e02fc030873302c61f140c140d3801a016634993010c0a1132010c001001a262443e80210e8a31143a8817f1d460052010c00d00e621540d38647105e20ac05f80950af62a944c38aa700421bcc6e5880d117a231c3b28a4700b21662039c0d3001a0f3c43e800100e61f143a291530a7a4dec6f68cd880e7003405f807301a61c84415882f034e04d40b182e9004d04d6033812386ce0d040de803d22e9034e303800c818f0e4c22381f31d9213aa039c00d034e181c069882f00e6009c16580bf025e15bc0b1882b018d034e000800d079e1f143a2861122a60c44758937b04424ef2039c00d00e60f3c43e85df0da61b34a3a4073801a069c3038067905620bc05f8095175a2a845538a9d0077199c3f64021a11636cc550400d824600340ac8a7b0042019c039872101a62a541648ae906fe18644db817b06a2000401d81e116562dc437d818d0f0a10ea006c0d30042019c039803b001a00040f0813507e2004c0bb418d8c32304421d837d108905de71b8216826b1c8400086ff02ee09d410a812f02da08d4030824d059219ec0c6814f16e21be437d87270da2511428990ad0f6a04d423884311ba208341de8dbb04820a8a0c6c67b0592126c01c860d03a6445a0bbc849080229a45718a83127e109c0db819681a7034c091c03b00e6019c0108ac3000203240978d751afa372206bd0d1025d034e000800d0076024644981bd068246e406980910319034e3a28979002a1cf4758855b0442122c3fd927b186a034c135407380ce000401d800d0246035c1a783111bea05dc0d9807282ef28143a289790bbe43dc0dc8c3516da01bc9cb828113e605dc9f340d782460004033803b01ae00320bdc001007600840f083f481af1d1418885df01620e74784849524f60ffc06b81b32305048e01d800100ce0084091800c82eb30d413241738b4a35d45a18a9c8247022c1b183f480e7023c18887451bea48b42ef874516da01cc0d0865c820300741fa40678002003401d8067024604020a4cd5d16d5048e34a808f0e8a50842e981b301fa1af42e1809f1bea07540918c8d199205d422186e2820300043a28c4512f20054996937f1fc22e149bc80010e8a04043cd84611de1040600087450a8a1ffa033c745188a019c047873e80e71d1478481490fdd019e3a28c45002a4de44bc80b1048a112a01dc03b013a00ec1c9830d00ce0084006800100e6111c080852f02d71d4c2b1889307260c341f08039189205ac1e3819d106613ac03a8019287e1bcc3fd805d02e505ae62485e90ea6158c223856f072600742f884eb00ea150c261843502d505ce1b7823f0ee105ae10b83f10c3217642e04101804200ec039800d00020b54252830d072643e4223408b85aa08740f3407380760e4c1f08067004201cc08085c1106613aa039c001001a019c2e380730115046e55d8ab321f22aba064c98b009b0c2c558403b80762b0c01d8abb0076019c1a88a4907ee30e201dc067004200340008893009a2c944db803b15f215bc52f80c915ae37d40be8a9511aa03a42158172819305642b1875305aa2ba430c8ccd086a1c042278c488077019c010800d02d60134000800d0042019c01d8ad714f60564449811b15d218642b490cb037a11343938d451e56161454a8a5f1fe210dc16483710daa0baa026c0670042003400080c9042a29cc0bd8a6b21f2299c0ef804c82f700340b5817b042903260338021001a03240d280ef04060874038c071048643e44c7830b1589090e4cb830b15b108766fa81b5112610ac36988b90881080e01080c9034a03bc033800d040601c44198304840703240d28067001a00040f3c8930bbe10ac0de86d31bea448c2208ff10f3a0b143e58014834b019c010800d03ce05ae1e380730d2a06d444985d301fa449437181a50ac205ac1f640738d2a06d444985c700e61b8c5a78c6483cf019c0f390cb10660a820f3c06702f7003444985d3037a11341618ff124660dc41528ee48237171c045c38701163b3c1628893037a45147f88411002a4a341f9408b8b8e0e1c4498c790b36005404582c302350326006889300ce0d4401080010ea60b54064827502c605b401d812f0cf6079c3c7801d054e05ec03087a91f6e32dc138866c83cf000401d812f0cf60b540b6856902c609d4160824d00c22e646e4847908ee23a429588608193003400082d500ce0084064807103bf0034065800111260d440ef8e370ef60a9c419943e83bf0b544498ad904de19ec3c78cef054d032616a804d00e3269c1858ae0809b00ec3a9801d05aa126c449835100e238dc3bd86fd1aea2bcc1fb8a4e80771d4c449804d0076032489183fd266d03264498c49037a3fc4946407186a209ba033c1df00ce03ac0338a65012a2a5c033c1e700ce008400680010dfe01c44bf821514e6298c0648a690c32041c53580cb14ce400441e807f108207061bc837b0085032e0da88930ac6032a083c619063243447ab868310810326539800105aa299c87c8a6b0b8e08b453092a7148501c6033800d00420004038809502c603240a790f90c0a04ba064c0c9012a05b40b18275036a224c2b180cb025e00e430681070f1e0a9c03087a911ea331c11a80c501f60d0413540c985aa)) (q (ReplayFast.packedGroup 6 0x2ab458e8a5f1bf20b4437582111fb22d640c3831719ce20341da8531084602dc451841f066a116a0dbc17f026a07cc0f085c70c72165c21a81b7152d07ce09a81e7835a00020f0ca9713162aec0d78ab883a7008c0d78a8b0eda4ae20dbc6a901ee35942338709247504d62d1817f000e31540db8135154a29f45568a4715422a8c6db8fd91b9e0cac48341b798aa06dc0e98b25152a2c4c5a98a5f1bf21bac1688ba51f9e3f646738b59077e077e298888083a731540e98b1503ab29549538a8a83a743bc0e58b0b151a00dc5d28fcf1b9a0b4484486750651072e877800d14a64a9c54441b7800231545528a7d155a291c5508aa31fb2373c68a89070c5221041b891f9152d001e013815902be08d414b885b1b9a001a09ac135163a2c244dc8a8a826b315409a837906f606c45928a9516261bac1688ba52202061c40683e507d21d944b081be836306bc585866b006d069e8448a0c82af055c6cc41a5954a261c53e8aad15422a8c37581e5215e373c4838629135e0cac354419da20e216c0c6c20703070ec42e5417b8c2617220b3c16702f505fe000884b223d059e0008c5506761aa407b8d65135e059c41f8b15163a2c2458b837b06f242bc313829082f72a94556816b948e05361fb814c82cf00048828b1f16562c340f2800c829b1aa455341359082184c30f8b0b133e2c4c0608b0881c32aec4c58ab9152e2b0c55b90ef0019025616e80008123122c93d40238776008a033cbb308d901766d9883d0c322b72023cbe71325009654286af150500863428eaa800b1ebc189847a8003001404e80011c7a001600085b900420014449832d012206f401291b9008e177c3698df5025615540708979002a01bc2ad82c5136a1ba402e9144800b00040338005042e0f8427682df041e00160008eb9034e000475c8a6f042a0014531876314f500860008067012a008400081230b7102560008021105620bc0d380bf1d7204d2033ce3d01390086010809d0042000419685b902ce05340338df502d60fc41f08bd5042e0254185876682d7224c0de91b90bbe1b4c2aa812b002a03842ad853b186a4a02033c0010b720cb40b3814d00ce0084223839307c20b541f8856702d60f140bd92f109d505ee3a985e900720b540de801d053203ec03481251b3a418a0b5c167029a0b54010806702d60b6a0a6c167112600841f08217000216e4012842b08b100860008e3d004229ec10a806714d629cc4bf81670d6200042dc83070bca05340bd877314d20c2c7ab8bb30a32051c5318ffd08622fe40bf86651892299c23a8d452252227c1df88bb030a08c41bc82d926060d920bfc02114f629cc0b3806710b2416414c8e1882f7000444985b9060e0b54533817b013d05360b3889300ce00845358a7b004a05340bdc6650cf60e820a6c02114e20094539800102ce29ec10a806714d616e4183809f14ce00e40bd860d029905ee44981b082cf019c0b385b7061a00141e28833003221620b3c067004229cc5358a6f1ca229ec00085b9060e059c04f8a6682cf29ec0b38a7114de175453582150d5e29a20b3c21512fe08ca0a8caed16162b2c58686b919f9047e171812f02c6027c0a740d384c22b2a063ca9d25aa2a6404fc1cb0529019e033809f013a00042dc832d0209027e03380010b720cb40828e3c80cf019c1f080010b72092404e4067800238f42dc90cb10f2008675c8000801b3f3c6e68b6080030084033809f018e003400080110f8a3ac43a2887b0a7a0adc053c1452702029a063c09f004200340d3882b017e20bc55d8abd15662a5c3798ea481632aec5598a7f155e05f4524409f801a019c0109357002101ce3098adc80cf0084006882f02ce03aa010c00d034e00040108067088e01cc05881f301170e4c41584eb1d9202fa039c447017e16dc03987c51d6211ac6e34073817e20ac0634067804201cc00681a70002019c045812f01a6058c308809f2935034e06980be8117019c0068001011602c63088557013f1e74a4187c51d6205443a280b1013e440c0bd408b80ce0084039800d034e022c05f87211056047c4d383d3163e2b84546861905920dfc0bd8acf16e2025440e8785031905ee0de887d0ac617a401c949500ba14a4208411f817e1c8408f803517320b3c1648983150a045e5418a810672291201ac1bd10fa158c2f480391892525402e869722ea00d408b411f90562b8c4d58af3151e05241648c490cca45d4147868c8117019c000802100e600340d3808b18f6047c04a8aa4823f177c05894950da61b3408f81bd10fa00d42088371224201bc993822b22ce1b047b44149963e26ac5798a8f15a205f452c4067804201cc00681a7105602fc00081490e42019c097816d046a09340af82c90cce2e640b187c51a6e3ac20a4c021001a02fc0008067025e15bc0a4816306220e920a4c00d034e02fc010812f01a715bc41580d30499019e010800d00ce069a079c56f021d034e37980f28043003402c802100e6003442a81a70c8e20ac05f80010292034c0b6824d1cba058a0a4c87d0e8a18447058bc90ea20522069c00d1056069c417802101a601cc42a8647017e05ec0bf8f531cba2b720bfcae11e922c2a0bdc4011535034e5868aa71e922b8a010c00d034e20bc41580bf01a6008409ac4ed042e01d41e2861306ee04d20bbc17f22a5) (ReplayFast.packedGroup 6 0x8bc1ac81b7150202e43548a8e81731eac166403780ee021400380b902ae269c5858ae1006e2a347e78dcd221a19d41688b43211210644c8813682af01dc00380850172168c3548ffd09f63f3c6e68d1508621e8c4c18483151d02e605c8111028f1e6c000806b056610bc42587051bda142426e871f003e43b461585e08223000489d927713c502e600087530a6d026e04a817a80db000419d8e2713c630d4036845f2756282c1ce83f509c20cbc39a8f4d2009021604a8007010a2a7404d8a9b063202e471b8111216d02e654e809b15360c64005c00115362a745d982931542261c552800b148e09a41fb8263154e0a6454c92ad02fa199453e84b325ed026e0e480af05aa026a057c135000102164c380771536021430c90b71c6e15a413c81b10a061612054d3e921c102160b58aa480ef00340034067811249c2006c001068e17345f7400b812a261c452883f154a1bfc02183f7148d001e00580eb00162b0c0058ab900162aec00580070dd631540f2800d152e2acc0108b611f862ac2006c00100161bac0f28c55000e019c0068ab300422d841bd88410c1a3e3455b406780162a5a02dc2d10b4e2032005c00b00fa058c3758007025e0564013827500b605b41ae880d19421bac82a82d9028e51cc7fe82670926082a02dc00b00fa058c3758007025e056401390af00b6019c077856f0cf64344406827103f1019e003800b00fa058c0ac86eb215e016c31c88930d520b0403b821a80b704bc01381590042058c7fe807d0dd609d40af82e3093a3564354856f1b92203465084770171002e005805b162a2c740ea8aa280b70254005800700b62c944db8af9155a2a5437582d1101a07942b78085042622dc47081ef040a2de202dc00b000e016c054805b00ce002c00386eb18aa079429381af015d016e033800b000e016c5528a8d15e22b841c882d1076e445c376857c80b7019c00580070dd631540f28527215e016c35880af020e0084483837b1f8621040ab8a82815f2a7453e921515360e441d4405b8a4e1bac0f28c55000e02bc006805a81532a94546865515e1019e00080070016019c0d68095106a1e7c42b92b71fca2eec05440678002019c09ac6391f19041e0d38a8480cf002c00381a500ce03368ee803680cf001c05d90ef17761eac354800d1619002e003800b162a2c745518aef1346019c56f81070ace3f0c7fe846d02961aa458b4067800e002c0338001163a2c5457790f9159a033433d833b1c4e21643d491e71bba224c25989b51d9e00e2066c09515de19ec4d18b090153184c2564067800e002c5778aa3163a2c540338ffd1eae0084205894701520ec40fb40a980021ac42bd833b040a529c41e883f09e20dec3174067800e2bbc58e8b0919761aa48f3400b800e002c592806700022bc419d910504f9019e000833b220a1aa458f400b812a002c00386eb18aa079403380cd1e822ba4650880d088a3f0c16c80a8819b001c0338af918aa1bac0f380b780020cec8828b2b16262e9405a86a880cf315400586eb03ca003448b813480b72bb456e941500cd002e1838007154a261c54e8aad0dd6245c0f2852720aa002c0f3921500ce2a6a005ca9d130e2a8496a8c1d1a9607ac4864007800e016c55c800700b62b0c003805b1576002c003805b152e168c62a90ef03a600340d38a7e800f002c05b85a302c6009c0ac807d000e05b411a86eb0d620b444068569034d016e00585a300b61ac40668b15163a2a8c4d18a8b03a6069e1db82d1034e37ea066c05b0d62002c05b80cd164a2ba44db8aad152a1bac0f982d101ee20342b48186819b016c358800b016e168c06689a715c20c2c0dbcaa5151a0edc1688037034f42245ff81b6819b016c48b81bf0d62315448b81af034e03320dfc0950dd6079462a805b016e2a6c0d881a7107a20fc31688a48363025485b81c72169069e07b818780021a2444981bd068e174c3e986e280b7025400580b700b62c5458e8b0915462a2c95c8adf23a63ff46e78d150f561d74420405b801602dc0d38b2515d22c4c4db8aad152a1bac77a8fcf174a0b440f2805b071a061c4068963037e142a0d3c00b016e06c45528b0b151a2b8487786231f9e373c5d28f2305a2069a0d8c00b016e168c3758bbb0a4e079485780af036200345448fe505a206de84888a0801706dc005819d01d506de0db8ab9036e2b0c0db8abb00161ac448b8c55026a06dc54b41f78d5248c20f9c6eb088a20f430c80cc83c31dec07b87c3100106de005819d80020cec0824135835e0814066c6eb03ca20f441f90fb06f6270421e838d239e0862005c0b70016009c075816302b201f40af816d0fea067435482c0801702dc62a800b15762ae456191cd0f1204d2005c09518aa02dc0058b1d1612474c25686d7135d002e04a8c55016e168c0db8b2515d22c4c5568a5f07063f6437584451f9e0fec00588c9101a161c16c80cc836f315405b80af036e2c2c570910d1dea106c10241b7a1de067400681af0d521ae209aca97001a2ada057c095154a2a6c550829b1546149c8868d151082355c057946f083102de09a80b702c6009c0ac806103da03ac022c8930002171c763822d008a3d341e5869118f249cc288864b03ee4862022c00109660cec2e38ec7200a529c03680450a220ac494640b798aa05fc0db8b25152a)))) (q (q (q (ReplayFast.packedGroup 6 0x2fc01a80590e420524406854d01e20b4416c811681e329f40878a9881db2a8c5458e0315bd032e0158007105603dc055c05d017d00ae003882b005603dc05f81e7015336cc585408980020d1c1ba407fa23e0002015c001000e20ac6b280f7017e00ac41e86130c3a187c62a883f00860de41f28089035a01fa044c35306aa203477185770bee1dd458b86c914b101fe62a8b090d0e070c5444043812a2a8c01bc1e5114900ae000882b01ee02fc19d84ab107a184c58491051619001e003803701d5001e01b8ac3006e2aec01b800713ea2a5c4f88a7e800f00dc55d8089006e00ac0038a9713162af41b9807e800f001c0158089006e2af43d58d3101520b5455b402b811200dc00386ff0eb602ac54b898b15620dcc2b48841107a0de41bd8043145e36dc0118ffd02660d6c015841e8157001c3c78d35015300040448037000e252408d4089806e2b0c01b8abb0196022463086a901521ac4044803701562af47c28f570f561bcc65990eb0d0a2ac465b829d081624ec5d98933090a13543b740cb81521ac42d186a9015700dc7c28abd0de632cc87590af07f102a601b8ac3006e2aec05580a900021aa401b8f850cca484c5ae8fbb01fe0f8c29690a68113000409a8037158600dc55d8089015327d487580a8811300dc04480aba5461eac054c6a9157902260008949000d00de01b8159004e058c03081ed006e058c0448007015202ac0ac819d028603ba055c16d02b2057c6d6841a815300040d6803700c20564013816303da00dc0ac808902be19ac003806d025e04ec2b782bc811300dc0ac802702c601840f68001000e00dc01380890152058c259814300d60d640a789e3025e0d7404240a982c601840ac92a7046a05640b186a90582093442d818d196502260b1806102b2055c11a8d4908fd019e0548000806f022401b8aad136e2c9400386ff14be032c574856900ce2a5416880ed112602ac57c88f5173205f43d48b2b0bf22b5a055ca5f152a08440a58a9505a22ba42b4801d17322caa033c089006e032c57485690c322c940038a5f155a26dc37f830700ce06740a18af915ae33346638475086e07346e391290cfa02ac07840cb800200dc0038a5f01122ab459280cb152a0b4400681ad15f215bc4db8b1311ea2034392802e819700dc5928007011205ac0368b1315f204ec416856f19022b5a044c037155a26dc59280070dfe297c0448a9505a2032c076816515f23d040be8b9915ae0a64595416594be0844117814b9bea25d40748107800206f41a385d3025103b6574821105a226dc589838319ea210441e83b3076a0dec1bc80ed008613fc28186b50b0a0f9c9c640ed890605940ef9222819706bc5928a5f152a084416889b7162633d41d983b512ea003457c80ed0cde27b2044c001006e001c52f8aad164a1bfc0ab806706b2050c259806b15f23d0456b89e3010b18ec17b406780022ba419d89b70706210441e837106f60de487082fd267203140ee858d0b0e140c20e8807071a010c0f888ae806f00dc04280070dfe041c0a580670e420224630802302e6032c30c8fc31c6e42dc2c283790a06010c3d8813681130224080cf6f0001022600080950296050c259833b060e224c61a89e30112145c97b866510b221743d483b10ff61c5418080c5216a08f4570809f1589022600089e3186a3184011814b028612cc37f93ab01121c44080860d107a01fc12c8af082031c8497b851d0cca133442c85fb0c324ca2044c4f10eb602243068841038220f2044c00109660cec97b851d09c214fc7a685f1011e010481540678002001c0b581730f5202240dd839901ca193c7f4859f08ae019c3e78100811300044498c350112117c89d817500de019c162825707e902260008c3527561c7c0fe8ecf00de167c2b080890a3a13841fa416b8002224c19d84b31c4e30d44f1845f0c964eac2cf851d0112136c38f8f4d05f2103c20681b5049d052e3cf8835076e215c0b5814b02861c849dd92c517ce026a0b5ca891306026a0a5c0010676389c2c0413b80020cec71381f4820f001c01b8085027605ec358810702d606bc0658c231f864c543548567063200840a481a502961ecc52041af8002224c31c86a9036230d40d793ab03f6117c7088b7522760b141468251036e156c00a868f1a7106de44989b5084a1b7a0d7c1b1035e30d40db80678002117c22b871500cd06de00086390e3e167c4ed80890ac2137c28341b1800218e40dd839901ca05e42cf8fe9109d06be1448000834b216c5a184c902962a3a0bdc0370276021405d80cd0f5605ac354814882d70004004813b8002001c09d8893096601ac61a89e30c764bdc332868b0d1e21647a680150f520b0c15881d7057101ae0008893067601ac0dd863f294e06247a6413b800e00dc042815702861aa40b58c5f02a21abc311813b00fe2bc2093c00106764d3c4288c3513c61c6422a812682d72b6456e93291975050e000833b0ea6050a0abc0010676389c4f1845f0c82326a09bc379071a010c05cc68300ef208442d4037806e01dc04280b9033a0372065cae1097244f200ec7530196007206ec0230b461e8c4c1830b150502e62d180b900461a843d18a888173000405c80dd216e0dc405440b980ba1dec000833b242610bc42587c107de0bf201bc0850b4600dc35881a7000e) (ReplayFast.packedGroup 6 0x14391813509a61a846d98613105a352c5d289b7155a2a543c486b705a2060449340b383ce045c057800510561aa43ad8723026a1a846d98613105a26dc58e8ad715f21e24692858f016e311c0598868826b2bb4565804b1625045e35480051056022405781170eb604d42b48619027204ec58e8b5b15ad04ee30c85690e4603d45408b5b151504e654c8b5b154504d6002872315d22a6c07a8a82822f0004044882b0d520cec082810380e6040c087c569021a0c2a081cae90d422b72039c61900e5021e000921316ba088404380d5033503d616881c481db0b646b940b18d363eea057c00501da02c415b80f50ef602bc0588133000203b42b180b1021e02bc00280f5284217a4081877b022e30d433481b901be18fc41f837102f23fa40a041038ef604cc0008ddd01be06e43c7877b07be00143dc863f0d1e1a2c37487f10fa23914826883e81eb001407680b1020602bc3a6942101ea04d408dce3f000103d600080ed0bd20014a1080b1020602bc2b1874d026a36746958f090cd201bc21a81fb02761c8407a860d023503d600081b901aa1b8409e82c70ffe25e407a8139024a0bd40bc413d8126023c2f8413b8f721a3c345897921ce005209ac0f7022e04ce1b9883c822f03dc55e81171079040e2b1874d0f7a2ce46a781ff26f22f1a057c00501da02c4087810307ea02ba081c0010ac61d340998b3902060a0c1408550826700042ed8ec71bb9046e2c28ab08233098c347813c822f2b0c41f816118c22a5c1bc8ab3156200842b38a41129e1ecc12381ce821f000400280b101da158c3a685e9067a19e43df808f03664e8c07d8d87024a1b8406a860d090219a45a3410b80022a9c8828aa281db000400280ed017e20ac085810f00ba1dec18a80f6821f043c076882b017e001418884ce821f0004004810b812a001407680bf0e9a00fc24780f180021f1419d8c2922ba45440d0916b1bfd03b605880ed27a203c405880ed27a2284c00240ed800202c412580050e9a03b408591cd0ef6043c9488d2b1c7e10d497491db095e4a8c3d48eb0821f1d343de8d4f19d61ff43fd82c70abe09ec7e6410b81da03c6058824b000a1d342439083252247343bd82ab167d03b6002874d00020c44071833d0f7e2772012ca95004a2a22020c0010e9a0cec3df8d4f014619e424080410d55032e000874d06761efc2438001188a1dda058c001000a152400440a18c1a26ba01ac0010bbe038c1a381bd1bea04aa019c001068e038c018c30103fa389c8958f1908be3ffa015c85f1852001e00080e3063e4982002c00501d600040028163000e009c01584ab046a0b44000882b049a02fc0d68032805700140b18007004e057c015814f006a053c415824d017e018c11a82d100660034018812e80c7000405f8c290c0e03a4097839f295100d60af80bf00fa094c0188089025d00ce72e816c805700040048c290c0e0d9c074819101cd00160028007105600d4015803302922aec00380bf0de6032c5598aaf0ade11d45ca8c811d06043c46a81a90cfa218a019c02b006600d40028007105604cc54b8abb000e02fc55e8ab10de615a4932880c805700040038033006a0014015882b017e036c9ab8a97157631843908ab1157a29245598aaf17320b6419c4033800200d4002802b000e20ac05f8abb016202840418063006502c605f803d00ca02b6630804c80cb000419e911f032a038c0fd839b21b6167c22b927a807b000419e80bf01060f5a01ac0050056001c4158753007a21ec16a8065015a2aec00380bf0e42428c01a40ad8bd2158c43d80bf0d2650445d886dd02e20fb2032c0010bd2158c3a9833d0962367471f80bd212a10241cd86e8807b00ac0028007105602fc55d803d00ca2adc55986131b6615bc333896d14fe2af45cc85fb061e1d7c911406580021d4c19e8d9d1c7e4d3c204837105e642dc5dc806515b900f60008007017e020c064403b8002050c00440058056001c002800110fa0d1c01d81bd07a600f420994a722ea0f6429494230fc61c6201dc82b163e269c05f8b0b00762bc4185800d15c100d66308721022e2a72019caed0ade1a1a002c001000e20ac00284ab035a00d402c81490de63184078400580020d1c0158007105602fc019800901422fbc00689e702921bcc06582d1101a15bc4cb8aed000a2b1a050c007105602fc05680a101532e4418540a193262b8c5418add158a0b44002cfcf000900ce0008347017e217c3038367028619940c8822726ba455488f80c50e4242d4962402b80562aec0588007105600ac0548d6501ee02fc08c80ed021600cc39080a0806721ec34992970065042e0858a9705a24efc40640338d2621ec41580bf0ac611945d88069188606cc019411981ee02fc9ab8721101a2a5c16b8ab915620dcc87d8445216a046442240b1800e20ac01580a901e6315408d80b10267000407985df10f61a4c8d385bd252e30fa08dc007105600ac05480f31aca02fc08d8ab30ade0286050880c823700042b180e310f646a414f812d199641a436340f38002038c88f8195050e455a065ca7d153a03cc54c40a9800e133c05f402b800200ac003882b1aca03dc05f80cb154a2b840548569095635ac54640cb800e20ac01580cb1aca3154078411794fa2a9c54d94450c41042e0858a8281e3000400384ab1056)) (q (ReplayFast.packedGroup 6 0x484062836a8007004402d802f00060014022805d01d601de0008745011e526c9a081fb186a1e6c4ef405d8f8a3ac43a2812f017e15bc0788ceb074a21ec05383d8805f000c008805b025e001405f87c50146385c2358dc7005e19940af82b705e2459a02dc0050022000c022805b0e8a3114075808f05e231b40bb405b800a382c00140458022009c0028003008a08d416880bf10560bec741812f101a03ac05f8569011205b2022c0eb00020cec1e78c2922a6454407480e680070014001802307ea00440028003004609340ac8027008a08d414b80eb05a209d402c806102da2ffc5a190892122282475f84070862082446c851505761dac4064045800a000c008815901d61d1408d805902da18d4097887502be098c07c4003802203ac008807d02b2009c0028723008a05b4001814f00b6094c2b4805d046a0b446b980f480bb01f413a8723033a04bc030815304f9016e03e816d06be0564391805d0d6201dc11a81a701ea1bb402d40778002224c19d80f90fa6183431d826d0b1a44ec672405d82da053c0ac815f1b9a017c02e87db0469017e0af807d02b209d409782e3183a066498a84fc80bb03fc01f4003802201140b6807d02b2009c002800300ba017c14b823701ad017e0b6827500821c4c126812f02a6018202ec56900fa057c335860f02262f4c37681f91019000e0b6807d02b209d400186b10d5209fc12682fb025e0d7488b82d7262a008419184fd195210c2001c16d00fa05640af8dcd00ba08d43ed800280bb057c0ac830700820bec065812f05c60b82022c001002205640138007008a01740d6800102b201f442e82e30d5209346fe8435234d01165e990d102be04bc1d5804500be08d2003c0010762001c14b405d800206b40088159004e0014391815f1b9a017411a829705a22d0c07a8ebf17fe42243b08b5105750176000801102b2057c02e812f183a0ec4003d005000e2f3a02ec00106760dd2021c38d099201da01fc3450a12010a008c00500ba02fc0468011007e04cc00080050022017401f87c51d621d1408d808d015e281403780e501ba21ec767812d0b3e115c0a240dd80ba02fc046848e807f0254000877b007e0c5443d89bc80bb0014008802307ea0044057805d000a008c0468119024e20fc1b880dd14fe2b0c93f87a9191a081c2a08a9681bb000406e9277186903760008745268234ac94380dc824f02348e6411980020044057805d000a1d149a08023023602343bd8d2b250e030c06e89f5158634ac3a2885b0f5241cc64685eb20ba089206ec7450236098c7848d2b07fe1a3c08c85e100de115421040c38496497c2b2405d8186004402e8004818700040028011015e1d1408d8023140a01bc07286450b3e115c06181fb1fd21a7478440c38282030c9f685e126f6480c0d09388817700041a385df17dd02e6000859f0b361c545ba408d8002001400880af0e8a02349a080b9011f00043a2887d0c2203c404740b9800a004401183f5015e02346fa80b9107a20fc3068371002a0044057800507060a6c076833114122d0c10387a9191902e60468005015e004401187450ef61c6421a928701ba02e4093884106f603b40148c61051600948ed80bb13220edc75f82d10ec2234c15d4029800203b43a28719250e4d04622877717920f04775802908421a7c2f041278ef61d1438c928701ba0e0c599883b01da0cc41db8b4305a2496a08bc1a10d5503b6000833b1bea1d140938811188a149205cc98715362a9c14d893b0f0a02e206ec7450e32046c449821f0d1e06d408c942300dd02e604a8841038e1632047c225011e1d441e883d4811b001402c801080bb008c1fa40598002281489d8745023601bc0728f4480471d1408d83a70b520472008c0230022016405f80af01ee2af454b898b155e2ae452486ed199e07a40f18dfd195a10e403d83e50e521d9407640598002045c01180bf002203dc057805d0956023402c8721017218641b58845018a0dc47a240b995c62b7ca508a82811b008c05f801101ee02bc54c8a9b154618646e2405d81ee017203dc61f235d010e000833b064e2f3c2e283cd1d6d008e00880af0046010c02ac0f7157a2abc55c81691561010e011801101ee2af44d78ab9000218346fe84351935008e08b801101ee02bc002872300aa0234021883f06f60de406e807b0172186430e8023158a2b64172838c8173045c0578011008603dc41f8371000a01543068df5017200560008893068e05bc0de82c3058a06242078015033e1a3c09092f701be245203dc011015e010c002811700f5037696f8e0480f701546fa80f700f6017430c901101ba2ba203dc60d017201ec3448872817303dc41f837906f602341c191d323ee0bbc3768c7d04e633b40ed8dcd01720e3208bc01101ee02de41f837123f20002059c1950001010e07b808d135e20fc0b08aa715461bb46768042802302cc4158ac301661aa4008875b000a1c8c17340118d5202cc00880c880372a6454d9387154500460598011016620ac0578005003602dc561401b80021ef42e384a91d8e08b46ee833f091a076412d8239003502de05986a90d422ada059c117000a20ac354875b015e1c8c059872100a609f40258ac71a162bba029cae925be014c57c404b958a2ba40258ad8816702cc0008117105606b4354875b015e) (ReplayFast.packedGroup 6 0x3b7c15983e31b0e03fc5f18086800b00040058007112612cc0028745023604040378c3514561fec97b87c7022e25e2002c0210016000c1968007020a00140ac854900a6023a002c0210016000c1968007020a1524047801b000205b42a4835f00060cb4082812f011e1c8440887c7012637d425980050b123334062860d25ee45ac66192608037002c391801b18c2063c1858ad9158a2b7c025825d21de065a010c001035a001e00580030042001c0ac8b130a92009c0768ca6804f00040ca8371227620fc5dc8a050d52003a003c00b000e009c0a180ec804f001c0058021005a009c0b6854900be053a016c00700160084001832d0a923184018802d10ba00042a48df50a4a214440887c71bda00fc91490ed14221aa4050403f800221446f6881124c2000433280d52456122c272916301a22842016c00100060cb440883b1200a2f3c110802d24f500c6185809b15b900b6245851f00060cb4272843308d21aa4278810b0d061d2a003c0010016000c1968e27000e28144f1400780160084001802d05c6001c42e402d80020cb471388111bda038c0ca911f24c20dc429a822124520c9c271800f107d0086005888d004205644db8aad15d203fc185803e8043002c001832d00023b7c6f68b5d01fe0ec442e866522c9002e001800b2616002c0168ac300622acc07980eb00062aec7ab8c23009a1ac41838a97156229247fe80210616159c5d98081080e10c447b88d900c22abc23a91291a8a227c45d8185077e08c416c83790e5e20fc0e8836880c300043a985630bd236743548e3f1f0a01bc33287b8809b2aec6118f57152e2ae455890ef1ffa008448b8bb3065100c63d28000805b002c075800b158600b40188ab318462aec95187ab157a0134354403180ca0382016c0010e0a0acc909801f07c6361c07f8fbb0059005e3e18ddd1001002e0058003002e00be11a833300c1005e005816300060cb40138017029e0564017819d011e43e4097402f80020c1c005816300060cb4013801702b2057c08f8b5d2426081c1d88cb317a611fa00bc00102c609d4004814300fa1bac00b81ad04ee312401c808f02da04bc1ae86650c1a0e5404a880d198e3fcc16c82d70229005e000816300fa1bac004830702b2057c00b816d0fea1e8468a812f05c6219460e4017800200240ac817f23f2447c171839721fa060c42e400b8002000c0058031014e005c6998009035a01c200bc001001612cc18380a70062224c001832d035a06f400b802f020230d44f18071164a2be456b8ae9013e145c38f806705f209ac0749128813f1b943328cde805f014c0c98ae115b22b1433d809e802f00040538031001606b439081bd1126000c1968bb1007600e4332860d002e2c944db8aad15f22c7457486eb072a00bc05784f1108a0de411140af800206f41f680df0d3209aa017c0390c1a06f44498bb10cca1e243c38222802f00040d68039007606f44498bb10cca000c057802f000206b40348893065a06f43bd800f0162143405a840f079a1f0c00b8778816b00041f588590f521de42d49004816300040d68069144502be68384c0814f0004005889300060cb40538d33001206f46fa8051802a4514209913b076201442b08c8510b9005600082c3058a01b4131801526424bda053c00b00060cb4047c0010966224c0de91b900da1b9431d826322760b140b7406d8d160eb2018c0010016224c001832d006234cc00485d3037a37d402dc12901fa11341618415082644ec1d880511dc900c60ce800a805f315441e8e370c3e2a6c56f80c115c1002e0008003005e002c6998009011e00bc005805b0dfe000c0238d330bea37347e780cd1ffa345425a82a9065a00c4354806c80630004071830103fa114400080b90061016e0018d33019a17d402d8c550666072c545405b8002002402d8b0b16122a247f28aed159612242938d8f0a660e2a02dc001012a033468a80030012315402d8fcf1ffa373420c84b512020aa419b84c505a20edc7ee405b80064b5454e80c7153221741848d90801700bc005805b0286023c56b8b25055e2c4a047c6a101a62c2a02dcc5500b620b43098db301361ad45928af9163a13fc37580b480b72c24550818f00b5002e000802f00060cb40058b2502ce055c7a0838315d21aa4067929c80170004017816702ae050c2928df50dfe214435489e309e2002c0a8806d98c23f3c6e6806d0ce219d4960808e80db08ec42c8623265101160008f4d25161aac7fa927a805f000c0228d33008e1a84017404794a60ccc544402f808a000c0448047005e3f3c03686ff1b9a017433a86a9014e20f404787831f522a3a053cb330c460c0c526408f907a04dc420406d808a00bc62a806d16162c240e58b1280db00040228009011200bc7e7806d00ba010e33a804280db025462a8b25163a0e0c54a92df15d21bac0f290bf0b1a1114156405d847637ec1984045808a017403680730002000c196884b011b21bc17e405d800231540bf921306160ec45748bd315b9010e3548042808b0004017817f05662d7407f842f109602c428482070a3e171423586a9008a051c90c405b9616030458940459aca2d14021c0f71f9e26bc41f834b0c462ccc31383791b9a264c021402f80062ab42fa8aa1154a0c1c523815b029900464c080e9000b00040d681bd02da))) (q (q (ReplayFast.packedGroup 6 0xe4c1e2805d07e216bc6fd805f094a01842238f571e6209546e6834280c3175c2ae405f80063a541a6405d80060c3401b84ed0cd616bc001804b09da02cc1b88bb880b7000c0258d5709d500de28c800300b60fc401b8393069a1bac186805d097a013c277805f222e111a02fc0030726061c6a484ea80bb00dc015808e80b7079c01bc519000613b41c9830d078a00dc25e805b07e2012c001834d0dd6111406c8dcd1a2a1064001804b00ae0d347e190ef0719016e0018037097a0f14276830d0112313422340378006012c1a6802b0d5200dc275405780062f52025c003042d00b603f804b005a088410040018966000202ac7a70001014e04a88dc80a3288c000404d93c60002025c9490001011e0b7800080870c84000403f87de000201ec0d5000100ee9a08000806f44140004035a5da0002019d261000100c689d8000805f44ac000402d96ba0002015c33b000100a61cc8000804f038c000401185fa0002007c301000100261c28000800f0e5c0004005868e0002001c005105e000a002c00701d600440148007000a002400780c900021d1471f8228801f000401480090e8a38fc002802b000e030c3bd802710790026002802b000600a4003800f005a0024017883302923e1433d8452805f00042e980e3234e0e2422f8608805b000400780050056000c014833d01b601c44258edf06da0bf2007c001000a000c0148007001e020c4198830805700a42ea8005027e001401480070baa02b40038029000600ac00285d5093650845588007012a38dc85b82790ad21864086800306a229fc55d802f11ba03646db80570d0210c44858380805700046ce82b48053001c0758029000a0026004800706e500a60148003005600b2017c09504f2000c1a88ab1157629fc452856901b236dc46e815d02aa1a042c5860106ae10c2016cf8d000100ae3068b4c805300140018b4d004f001c0844011800e2b0a007c0730013001c0878ab0800f000c41780010012056400192ed02da001c1a38df7070a0bfc4b380d508aa03143cd803b1a56001420b81bd1126103c7f883c7089a03ba004c001000e0d1c0018df7070a0bfc4b380d508aa0314976879b007634ac0028009037a224c2b08ff1081e068c1e384db089a1474038860d0c05002600790b51325001e000800325da0d1c1c2882f000e056403e80091bea009c0de889302de3fc420783c7089a04bc0088014804f053c12980048013000400192ed02da20bc0ac835100120c1c86585490f4e04bc17181631eae3c4442c885d03161edc48640078002000c41792ed068e0e140038df5004e06f4449816f1fe2103c1d883c7089a318400a80530616434456c402782060012007c30b00622ba2003c00100064bb400485490f4e20cc04a8c5500060d4407b89af1aca20fc8e98ced02c200da002c519000700140018007004e0cb4007930b00522acc05f80eb1562308c185402987ae0002013c0010006001c985800f00ca175488f8195129237d40fe839b0132326c0d587170149009630c856900f62114406837905b20b5c1ad82d317c9003e0018007004a2ac4002882b001e03ac71b80be804b000c002882b001e001c98580eb017e03cc2474007800200140018025000e00bc2558143000200f46f68c2906ce018c0c891f502c645ac75840078006009c0148007000a02a405f4029800200142558025007a02fc013807310be000c196814301da0d9c0c8935d0119009e0008025000a02fc001832d01c617545f780bb001a455401385f50c620ccc527856f105601dc1dc4027800200342ea80e31852217c088803324f6117c05c850d08661cdc1138093092d00960008005017e000c012802f185212ac07480ff02be25b409740258002000c0128005004e12ac00380bf1056003c71b4027800a0094001882b001e02ac0024025800200140108009006a00140108003017e01e4023402180560002005c3750001001e9028a4c800b000c002930b0002002c001832d004206f4003874502364d3c00d87c712f2008c2b0879b145634ac97b8455034203541354023800206f4a53806f0db6037c135401b8e8a224c00d85610f361fea00dc0010e8a143a003c001000e00140018009004206b40de88931bea34cc017832d00360142010c005000634cc017800b0bea001c0238021008e34cc0178025066637ba010c05900061a84354800f016d001e000800500060cb469980091bea001c44981bd0ba6016a003c001000a002400580070e8a046c006802322561e6c1fa8028800f000c0028047005e34cc2fa800700ba1a8402140078002000c1968374800b00040058003065a001401080070e8a046c9a780271bea00b404b871d063a06cc0d5826b186a01bc06a84551a5500b60008745269e1f1c1f18eb101220c92013c0010e8a4d3c2b185e90cf219a40d980fb01aa0492003c003000a002c003802101e603ac561802700361aa402a402780020cb43a685e9014619e43df8097036603ec1d8812501aa120491f873a804300040058003000a0cb40038ac300421d1408d909d004e37d40618c35017a1c5c06f812b1ffe1492013c32d0146025c1d882bf10b90086000800700060014196800b01d62acc561802101c6065488f89dd050a0e6c00f82210faa118c64d4021956e1abc5584007800200140058003065a) (ReplayFast.packedGroup 5 0xc04e804b0006003400383f11c6e002a006c04b0006001c00080750082160c1f8800b0c321d040018007000201d402084a5069a0fc4005819d1d2a13b2005c003013a012c001800b1126001c0068df5002a011c01480310ac218ec97b868f03c2005c3fc400d800a158c62480391cd601b2005c04b0006001c276834d07e23bd43e64007800602740008059000602740018035000a001c006882b00161674008400d8006001c25e8035078a0c341db81e7001a16dc42e400d806a0222003c00303ce13b40028027000202cc03f80331bda001c87e8021005a4634193830d088e11ac8bb4001800602740018001001e048c00c8003000200340458446801f000c000882b09d602fc006800f105e000c223856f07261bcc2d8400f8006003400080bf088e15bc2db800f0726050c0984019905e013a007c0030726000441584eb0de6003c1f8882f0006012c02b807509d602fc01283c4801f000c000800d072620ac27586f3001e20bc008c003017e111c2b785b0801f0084000400d8096000c00080bf001a0fc441580751c6d0036000882f01110006001809d0006012c1868001001e01d46d984ed072613ac27780110019003e419800d80060274001800d0002003c1868393003a111c00c8703009e050c29740198006000400e800f001a0e4c001830d003e006200ec0030096000400683f10ad20e4c00e84eb00ea1bcc6d9805f09d90076001800f09de0f1418683930056067400e84bd1bea084408380e9063500ae02b804b00060c34000809b09d9007e001804b07e218643a98e97086a3e92006c003013a012c0018001001e0c341c9800d003e111c03a8db309da0b54297401f8006003c3c78d3500020c341c9800d0033000c297844680031464001809d000600641c986a909d60c3403a83c5003e13b400091ef09790006001802b088e0fc42b3800f072601ac0a18001009a0214252401980060c343548019001e0f140ab8b43097900ae001809d00060034277830d07261aa42758075003e13b41ac8360803f000c025910d07e10036006800f80060274001830d0726016c007883309d6000c277801180aa0d82007c00300b600dc1c9834d0dd60c341e2805d07e215a403084470cf6337c25280110b62158c449943100d2003a008c00300ae012c1c9834d07e215a430c86eb061a13ac03a80190fbd003e0078ded0f85003e015800f0f260142007c893005606f48dc80b1075e097c24c85a9003e01140078011007e4bf2030c003006e01741f8856900b60e4c1a686eb00bf06742d8405d83ce016e0258003006e0d34276861300b620cc001804b006e13b4309830d0cd6)) (q (ReplayFast.packedGroup 3 0xe9c1ee811c8017000c025800707e21aa403a910c8013000c04e804b0006001c1f8800b0c32005400180170b3a003c2b18001001600442238893001a001c1f88005007201a473591171886013c35280090345005e007889300021ef402487950e9a324c017400f8006012c276800f1b66002a008c04b0006001c1f8800b0c3200040088237002b160c7d240118006002c1a6800707e213b40088e9509490046025800309da001c1f8834d0002420c77a84ea801f000c0258007000201d43de877b001e224c024858307e226c4005400f8006012c02b800d00ea20ac18684bd000e0fc400586190ad213b43358052801b) (q (ReplayFast.packedGroup 1 0x6f400d87c712f2008c3cd8a2b0ac234ac3728455034200f4135400d8012010c000400b8006012c00383f109da002c71b8003000200243a2811b0026) (ReplayFast.packedGroup 0 0x1809d000e00040048745001a00ec0058893000200243a2811b000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458783 : (runProg 6 (evenMask 217) (s2458783,get4 s2458783 0) p2458783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h64 h76 h84 h120 h122 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458783 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2909 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z894 u84 84),Z3978,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1626,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u120 Z3301 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1095 70),Z4065,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1775,Z2398⟩,⟨⟨Z512,Z3581,Z512,Z512⟩,⟨(R (R Z1319 u89 89) u122 122),Z4135,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1923 6),Z2547⟩,⟨⟨(R u7 Z694 7),Z3908,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1502 u32 32),Z2126,Z2760⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3104 u122 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z939,Z3996,Z939,Z939⟩,(R u1 Z1653 1),Z2340⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3323,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1130 7),Z4082,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1806,Z2425⟩,⟨⟨(R u76 Z574 76),Z3641,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1365,Z4155,Z1365,Z1365⟩,(R u7 Z1962 7),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z730 71),Z3924,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1525,(R Z2169 u122 122),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1008,Z4014,Z1008,Z1008⟩,Z1705,Z2360⟩,⟨⟨(R u65 Z405 65),Z3390,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u120 Z1193 120),(R Z4100 u32 32),(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1844,Z2463⟩,⟨⟨Z613,Z3743,Z613,Z613⟩,(R u76 Z1407 76),(R u71 Z2000 71),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z792,Z3942,Z792,Z792⟩,(R Z1555 u32 32),(R (R Z2220 u105 105) u123 123),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1053 u69 69),Z4048,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1741,Z2380⟩,⟨⟨(R u76 Z460 76),Z3488,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨Z1272,Z4117,Z1272,Z1272⟩,Z1884,Z2483⟩,⟨⟨(R u6 Z653 6),Z3824,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1442,(R u120 Z2051 120),Z2704⟩,⟨⟨Z847,Z3960,Z847,Z847⟩,Z1583,Z2263,(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2927 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z900,Z3984,Z900,Z900⟩,Z1631,(R u125 Z2318 125)⟩,⟨⟨(R u71 Z308 71),(R u120 Z3305 120),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1102 70),Z4069,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1783,Z2409⟩,⟨⟨Z526,Z3598,Z526,Z526⟩,⟨Z1328,Z4140,Z1328,Z1328⟩,(R u70 Z1935 70),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z701 7),Z3912,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1510,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2771⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u125 (R u121 Z3138 121) 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z948 u84 84),Z4000,(R Z948 u84 84),(R Z948 u84 84)⟩,(R u1 Z1659 1),Z2345⟩,⟨⟨Z368,Z3353,Z368,Z368⟩,⟨(R u71 Z1144 71),Z4087,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2431⟩,⟨⟨(R u76 Z578 76),Z3661,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1373 u123 123),Z4160,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1971 7),Z2613⟩,⟨⟨(R (R Z760 u12 12) u32 32),Z3928,(R (R Z760 u12 12) u32 32),(R (R Z760 u12 12) u32 32)⟩,Z1530,Z2185,Z2806⟩⟩,⟨⟨⟨(R Z162 u12 12),(R u125 Z3187 125),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1022,(R (R Z4035 u32 32) u84 84),Z1022,Z1022⟩,Z1716,Z2365⟩,⟨⟨Z431,Z3417,Z431,Z431⟩,⟨(R u57 Z1220 57),Z4104,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1850,Z2468⟩,⟨⟨(R Z628 u69 69),Z3754,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1414,Z2005,Z2676⟩,⟨⟨(R u1 Z802 1),Z3948,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1564,Z2251,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u125 Z3251 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1057,Z4052,Z1057,Z1057⟩,Z1745,Z2384⟩,⟨⟨Z474,Z3498,Z474,Z474⟩,⟨Z1286,Z4122,Z1286,Z1286⟩,(R Z1900 u69 69),Z2487⟩,⟨⟨(R u70 Z667 70),Z3868,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2070 57),Z2712⟩,⟨⟨Z858,Z3964,Z858,Z858⟩,Z1614,(R u76 Z2267 76),(R u120 Z2896 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3095,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,Z3988,Z907,Z907⟩,Z1637,Z2331⟩,⟨⟨(R u71 Z312 71),Z3309,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1116 7),Z4074,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1794,Z2413⟩,⟨⟨(R u76 Z557 76),Z3606,(R u76 Z557 76),(R u76 Z557 76)⟩,⟨Z1339,Z4145,Z1339,Z1339⟩,(R u70 Z1944 70),Z2579⟩,⟨⟨(R u71 Z714 71),Z3916,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1514,Z2156,(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u125 (R u121 Z3148 121) 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z959,Z4004,Z959,Z959⟩,(R u65 Z1679 65),Z2352⟩,⟨⟨(R u1 Z377 1),Z3376,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1152 71),(R Z4091 u32 32),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1828,Z2435⟩,⟨⟨Z596,Z3668,Z596,Z596⟩,⟨Z1379,Z4167,Z1379,Z1379⟩,(R u7 Z1977 7),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u76 Z771 76),Z3934,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1534,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2820⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3204,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1031,(R Z4039 u84 84),Z1031,Z1031⟩,Z1722,Z2369⟩,⟨⟨(R Z447 u12 12),Z3427,(R Z447 u12 12),(R Z447 u12 12)⟩,⟨(R u57 Z1229 57),Z4108,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1866,Z2472⟩,⟨⟨(R u6 Z635 6),Z3773,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1428,(R Z2034 u56 56),(R u120 Z2684 120)⟩,⟨⟨(R u1 Z811 1),Z3952,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1569,Z2255,Z2845⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3262 u123 123),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1069 6),Z4056,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1751,Z2388⟩,⟨⟨(R Z495 u12 12),Z3517,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨(R (R Z1294 u58 58) u154 154),Z4126,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1905,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z674 70),Z3898,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1481,(R u57 Z2078 57),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z868,Z3968,Z868,Z868⟩,Z1618,Z2276,(R u120 Z2900 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3100 u122 122) u123 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z923,Z3992,Z923,Z923⟩,(R u1 Z1644 1),Z2335⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3318,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1124 7),Z4078,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1798,Z2418⟩,⟨⟨(R u76 Z564 76),Z3613,(R u76 Z564 76),(R u76 Z564 76)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4150,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R u70 Z1950 70),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z723 71),Z3920,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1519,(R Z2165 u105 105),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3158,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z975 u52 52) u148 148),Z4010,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1696,Z2356⟩,⟨⟨(R u1 Z385 1),Z3384,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1158,(R Z4095 u32 32),Z1158,Z1158⟩,Z1837,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z607,Z3696,Z607,Z607⟩,(R (R Z1400 u12 12) u32 32),(R u71 Z1993 71),Z2639⟩,⟨⟨(R u76 Z778 76),Z3938,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1549,Z2203,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1039,(R Z4043 u84 84),Z1039,Z1039⟩,Z1730,Z2376⟩,⟨⟨Z453,Z3446,Z453,Z453⟩,⟨(R u57 Z1235 57),Z4113,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1876 u5 5),Z2476⟩,⟨⟨(R u6 Z644 6),Z3818,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1433,(R u120 Z2043 120),(R Z2697 u84 84)⟩,⟨⟨(R u65 Z830 65),Z3956,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1578,(R u76 Z2259 76),(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3297,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1077 6),Z4061,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1763,Z2393⟩,⟨⟨(R u76 Z504 76),Z3545,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨Z1312,Z4131,Z1312,Z1312⟩,(R u6 Z1915 6),(R u57 Z2505 57)⟩,⟨⟨Z682,Z3902,Z682,Z682⟩,Z1490,Z2086,(R Z2749 u113 113)⟩,⟨⟨Z878,Z3974,Z878,Z878⟩,Z1622,Z2283,(R u120 Z2904 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z2910 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z895 u84 84),(R Z3981 u84 84),(R Z895 u84 84),(R Z895 u84 84)⟩,Z1627,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 Z301 71),Z3302,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1097 70),Z4066,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1777,Z2399⟩,⟨⟨Z513,Z3582,Z513,Z513⟩,⟨(R (R Z1320 u89 89) u122 122),Z4137,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1924 6),Z2548⟩,⟨⟨(R u7 Z695 7),Z3909,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1505 u32 32),Z2135,Z2761⟩⟩,⟨⟨⟨Z35,(R u125 (R u121 Z3132 121) 125),Z35,Z35⟩,⟨Z942,Z3997,Z942,Z942⟩,(R u1 Z1655 1),Z2341⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3327,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1132 u151 151),Z4083,(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2427⟩,⟨⟨(R u76 Z575 76),Z3642,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4156,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1965 7),Z2594⟩,⟨⟨(R u71 Z732 71),Z3925,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1526,Z2170,Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1009,(R Z4032 u84 84),Z1009,Z1009⟩,Z1707,Z2361⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3412,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u120 Z1198 120),(R Z4101 u32 32),(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1846,Z2464⟩,⟨⟨Z618,Z3745,Z618,Z618⟩,Z1408,(R u71 Z2002 71),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u1 Z795 1),(R Z3945 u84 84),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1561,(R Z2221 u123 123),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u125 Z3239 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1054 u69 69),Z4049,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1742,Z2381⟩,⟨⟨(R u76 Z463 76),Z3489,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨Z1274,Z4118,Z1274,Z1274⟩,Z1886,Z2484⟩,⟨⟨(R Z656 u142 142),Z3825,(R Z656 u142 142),(R Z656 u142 142)⟩,(R (R Z1450 u61 61) u157 157),(R u120 Z2054 120),Z2706⟩,⟨⟨Z849,Z3961,Z849,Z849⟩,Z1584,(R u76 Z2264 76),(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2928 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z902,Z3985,Z902,Z902⟩,Z1634,(R Z2324 u105 105)⟩,⟨⟨(R u71 Z309 71),Z3306,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1103 70),Z4070,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1784,Z2410⟩,⟨⟨(R u76 Z554 76),Z3599,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨Z1333,Z4141,Z1333,Z1333⟩,(R u70 Z1938 70),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z703 7),(R Z3913 u32 32),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1511,(R (R Z2142 u58 58) u170 170),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u125 (R u121 Z3142 121) 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z949 u84 84),Z4001,(R Z949 u84 84),(R Z949 u84 84)⟩,(R Z1661 u161 161),Z2346⟩,⟨⟨(R u1 Z370 1),Z3372,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1146 71),Z4088,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2432⟩,⟨⟨(R u76 Z579 76),Z3663,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4161,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1973 7),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u76 Z766 76),Z3929,(R u76 Z766 76),(R u76 Z766 76)⟩,Z1531,Z2188,Z2817⟩⟩,⟨⟨⟨(R Z163 u12 12),(R u125 Z3192 125),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1025 u5 5),(R Z4036 u84 84),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1718,Z2366⟩,⟨⟨Z440,Z3422,Z440,Z440⟩,⟨(R u57 Z1223 57),Z4105,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1851,Z2469⟩,⟨⟨(R Z630 u69 69),Z3756,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u76 Z1417 76),Z2011,(R u120 Z2678 120)⟩,⟨⟨(R u1 Z804 1),Z3949,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1565,Z2252,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u125 Z3252 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1063 6),Z4053,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1746,Z2385⟩,⟨⟨Z486,Z3500,Z486,Z486⟩,⟨(R (R Z1291 u58 58) u154 154),Z4123,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,(R Z1901 u69 69),(R u57 Z2490 57)⟩,⟨⟨(R u70 Z668 70),Z3895,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2072 57),Z2713⟩,⟨⟨Z860,Z3965,Z860,Z860⟩,Z1615,(R u76 Z2268 76),(R u120 Z2897 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3096,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z913,(R Z3989 u32 32),Z913,Z913⟩,Z1638,Z2332⟩,⟨⟨(R u71 Z313 71),(R u120 Z3310 120),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1118 7),Z4075,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1795,Z2414⟩,⟨⟨(R u76 Z558 76),Z3609,(R u76 Z558 76),(R u76 Z558 76)⟩,⟨(R (R Z1344 u59 59) u155 155),Z4146,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,(R u70 Z1946 70),Z2580⟩,⟨⟨(R u71 Z717 71),Z3917,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1516,Z2158,(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u125 (R u121 Z3149 121) 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z972 u148 148),Z4005,(R Z972 u148 148),(R Z972 u148 148)⟩,(R (R Z1687 u105 105) u113 113),Z2353⟩,⟨⟨(R u1 Z379 1),Z3378,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1153 71),(R Z4092 u32 32),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1829,Z2437⟩,⟨⟨Z599,Z3670,Z599,Z599⟩,Z1384,(R u7 Z1978 7),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u76 Z772 76),Z3935,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1545,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2821⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3210 u122 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1032,(R Z4040 u84 84),Z1032,Z1032⟩,Z1724,Z2371⟩,⟨⟨(R u76 Z448 76),Z3441,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u57 Z1231 57),Z4110,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1869,Z2473⟩,⟨⟨(R u6 Z638 6),Z3810,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1429,(R Z2035 u56 56),(R u120 Z2685 120)⟩,⟨⟨(R Z814 u145 145),(R Z3953 u32 32),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1570,(R u76 Z2256 76),Z2849⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u120 Z3292 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1071 6),Z4057,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1752,Z2389⟩,⟨⟨(R Z496 u12 12),Z3519,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨(R (R Z1295 u58 58) u154 154),Z4127,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R u6 Z1909 6),(R u57 Z2499 57)⟩,⟨⟨(R u70 Z676 70),Z3899,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1486,(R u57 Z2080 57),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z870,Z3969,Z870,Z870⟩,Z1619,Z2278,(R u120 Z2901 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3101 u122 122) u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,Z3993,Z924,Z924⟩,(R u1 Z1647 1),Z2336⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3319,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1126 7),Z4079,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1799,Z2419⟩,⟨⟨(R u76 Z565 76),Z3632,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨(R (R Z1348 u59 59) u155 155),Z4151,(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,(R u70 Z1951 70),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z726 71),Z3921,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1520,(R (R Z2166 u105 105) u122 122),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3178,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z976 u52 52) u148 148),Z4011,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1698,Z2357⟩,⟨⟨(R u1 Z386 1),Z3385,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1163,(R Z4096 u32 32),Z1163,Z1163⟩,Z1839,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z609,Z3697,Z609,Z609⟩,Z1402,(R u71 Z1994 71),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z781,Z3939,Z781,Z781⟩,Z1550,Z2214,(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1043,(R Z4045 u84 84),Z1043,Z1043⟩,Z1731,Z2377⟩,⟨⟨Z454,Z3469,Z454,Z454⟩,⟨Z1237,Z4114,Z1237,Z1237⟩,Z1879,Z2477⟩,⟨⟨(R u6 Z647 6),Z3820,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1434,(R u120 Z2045 120),Z2700⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3957,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1579,Z2260,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u120 Z3298 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1086 70),Z4062,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1768,Z2394⟩,⟨⟨(R u76 Z506 76),Z3546,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨(R Z1316 u89 89),Z4132,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u6 Z1918 6),(R u57 Z2506 57)⟩,⟨⟨Z686,(R Z3905 u84 84),Z686,Z686⟩,Z1491,Z2117,Z2753⟩,⟨⟨Z880,Z3975,Z880,Z880⟩,Z1623,(R (R Z2297 u61 61) u173 173),(R u120 Z2906 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z2911 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z897 u84 84),(R Z3982 u84 84),(R Z897 u84 84),(R Z897 u84 84)⟩,Z1628,(R u125 Z2305 125)⟩,⟨⟨(R u71 Z302 71),Z3303,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1099 70),Z4067,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1778,Z2401⟩,⟨⟨Z516,Z3583,Z516,Z516⟩,⟨(R Z1321 u122 122),Z4138,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1925 6),Z2551⟩,⟨⟨(R u7 Z697 7),Z3910,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1508,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2762⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u125 (R u121 Z3136 121) 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z945 u84 84),Z3998,(R Z945 u84 84),(R Z945 u84 84)⟩,(R u1 Z1656 1),Z2342⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3328,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1139 71),Z4084,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1821 u44 44) u164 164),Z2429⟩,⟨⟨(R u76 Z576 76),Z3645,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4157,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1967 7),Z2606⟩,⟨⟨Z735,Z3926,Z735,Z735⟩,Z1528,Z2181,Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1013,(R Z4033 u84 84),Z1013,Z1013⟩,Z1710,Z2362⟩,⟨⟨Z421,Z3413,Z421,Z421⟩,⟨(R u120 Z1204 120),Z4102,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1847,Z2466⟩,⟨⟨Z619,Z3746,Z619,Z619⟩,(R u76 Z1411 76),(R u71 Z2003 71),(R u120 Z2674 120)⟩,⟨⟨(R u1 Z798 1),(R Z3946 u84 84),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1562,(R (R Z2222 u105 105) u123 123),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u125 Z3241 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1055 u69 69),(R Z4050 u32 32),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1743,Z2382⟩,⟨⟨Z466,Z3491,Z466,Z466⟩,⟨Z1275,Z4120,Z1275,Z1275⟩,Z1889,Z2485⟩,⟨⟨(R u70 Z661 70),Z3854,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1451 u61 61) u157 157),Z2059,Z2707⟩,⟨⟨Z854,Z3962,Z854,Z854⟩,Z1585,(R u76 Z2265 76),(R u120 Z2893 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z903,Z3986,Z903,Z903⟩,Z1635,Z2329⟩,⟨⟨(R u71 Z310 71),(R u120 Z3307 120),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1105,Z4071,Z1105,Z1105⟩,Z1786,Z2411⟩,⟨⟨(R u76 Z555 76),Z3602,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨Z1334,Z4142,Z1334,Z1334⟩,(R u70 Z1940 70),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z704 7),(R Z3914 u32 32),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1512,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u125 (R u121 Z3143 121) 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z953,Z4002,Z953,Z953⟩,(R u65 Z1670 65),Z2348⟩,⟨⟨(R u1 Z373 1),Z3373,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1148 71),Z4089,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2433⟩,⟨⟨Z580,Z3665,Z580,Z580⟩,⟨Z1375,Z4165,Z1375,Z1375⟩,(R u7 Z1974 7),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z768,Z3930,Z768,Z768⟩,Z1532,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2818⟩⟩,⟨⟨⟨(R Z190 u84 84),(R u125 Z3193 125),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1027 u5 5),(R Z4037 u84 84),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1720,Z2367⟩,⟨⟨(R Z442 u12 12),Z3424,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R u57 Z1225 57),Z4106,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1852,Z2470⟩,⟨⟨(R Z631 u69 69),Z3757,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u76 Z1420 76),Z2016,(R u120 Z2679 120)⟩,⟨⟨(R u1 Z806 1),Z3950,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1566,(R u76 Z2253 76),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u125 Z3253 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1065 6),Z4054,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1748,Z2386⟩,⟨⟨Z490,Z3501,Z490,Z490⟩,⟨(R (R Z1292 u58 58) u154 154),Z4124,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,(R Z1902 u69 69),(R u57 Z2493 57)⟩,⟨⟨(R u70 Z670 70),Z3896,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u125 Z1458 125),(R u57 Z2074 57),Z2719⟩,⟨⟨Z863,Z3966,Z863,Z863⟩,Z1616,(R u76 Z2269 76),(R u120 Z2898 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3098,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z916,(R Z3990 u32 32),Z916,Z916⟩,Z1639,Z2333⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3313,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1120 7),Z4076,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1796,Z2415⟩,⟨⟨(R u76 Z560 76),Z3610,(R u76 Z560 76),(R u76 Z560 76)⟩,⟨(R (R Z1345 u59 59) u155 155),Z4147,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,(R u70 Z1947 70),Z2583⟩,⟨⟨(R u71 Z720 71),Z3918,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1517,Z2161,(R u120 Z2783 120)⟩⟩,⟨⟨⟨Z88,(R u125 (R u121 Z3150 121) 125),Z88,Z88⟩,⟨(R (R Z973 u52 52) u148 148),Z4006,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1693,Z2354⟩,⟨⟨(R u1 Z382 1),Z3380,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1155 71),(R Z4093 u32 32),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1835,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z601 u5 5),Z3689,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1390,(R u71 Z1988 71),Z2627⟩,⟨⟨Z775,Z3936,Z775,Z775⟩,Z1546,(R (R Z2196 u59 59) u171 171),Z2823⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3211,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1035,(R Z4041 u84 84),Z1035,Z1035⟩,Z1725,Z2372⟩,⟨⟨(R u76 Z450 76),Z3443,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u57 Z1232 57),Z4111,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1874 u5 5),Z2474⟩,⟨⟨(R u6 Z641 6),Z3816,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1430,(R u120 Z2040 120),Z2687⟩,⟨⟨(R u65 Z821 65),(R Z3954 u32 32),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1572,Z2257,Z2850⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u120 Z3295 120),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1074 6),Z4058,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1754,Z2390⟩,⟨⟨(R u76 Z501 76),Z3522,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1306,Z4129,Z1306,Z1306⟩,(R u6 Z1912 6),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z677 70),Z3900,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1487,(R u57 Z2081 57),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z871,Z3970,Z871,Z871⟩,Z1620,Z2280,(R u120 Z2902 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3102 u122 122) u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z3994,Z935,Z935⟩,(R u1 Z1649 1),Z2337⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3320,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1127 7),Z4080,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1800,Z2420⟩,⟨⟨(R u76 Z566 76),Z3633,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨Z1354,Z4152,Z1354,Z1354⟩,Z1952,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z727 71),Z3922,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1522,(R (R Z2167 u105 105) u122 122),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z977 u52 52) u148 148),Z4012,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1701,Z2358⟩,⟨⟨(R u65 Z396 65),Z3386,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R (R Z1187 u32 32) u56 56),(R Z4097 u32 32),(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1841,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z610,Z3703,Z610,Z610⟩,(R u76 Z1404 76),(R u71 Z1997 71),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u76 Z784 76),Z3940,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1552,(R (R Z2217 u105 105) u123 123),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1048,(R Z4046 u84 84),Z1048,Z1048⟩,Z1733,Z2378⟩,⟨⟨Z457,Z3470,Z457,Z457⟩,⟨Z1269,Z4115,Z1269,Z1269⟩,Z1880,Z2479⟩,⟨⟨(R u6 Z650 6),Z3821,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1439,Z2048,Z2701⟩,⟨⟨Z845,Z3958,Z845,Z845⟩,Z1581,Z2261,(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u120 Z3299 120),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1089 70),Z4063,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1769,Z2395⟩,⟨⟨(R u76 Z507 76),Z3550,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4133,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1920 6),Z2511⟩,⟨⟨(R u7 Z688 7),(R Z3906 u84 84),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1499,Z2122,Z2758⟩,⟨⟨Z889,Z3976,Z889,Z889⟩,Z1624,(R (R Z2299 u61 61) u173 173),(R u120 Z2907 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2926 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,Z3983,Z898,Z898⟩,Z1629,(R u125 Z2316 125)⟩,⟨⟨(R u71 Z303 71),(R u120 Z3304 120),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1100 70),Z4068,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1780,Z2404⟩,⟨⟨Z519,Z3585,Z519,Z519⟩,⟨Z1322,Z4139,Z1322,Z1322⟩,(R Z1926 u166 166),Z2560⟩,⟨⟨(R u7 Z700 7),Z3911,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1509,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2770⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u125 (R u121 Z3137 121) 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z947 u84 84),Z3999,(R Z947 u84 84),(R Z947 u84 84)⟩,(R u1 Z1658 1),Z2343⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3351,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1142 71),Z4085,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1822 u52 52) u164 164),Z2430⟩,⟨⟨(R u76 Z577 76),Z3651,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4159,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1968 7),Z2610⟩,⟨⟨Z739,Z3927,Z739,Z739⟩,Z1529,Z2183,Z2804⟩⟩,⟨⟨⟨Z141,(R u125 Z3186 125),Z141,Z141⟩,⟨Z1019,(R Z4034 u84 84),Z1019,Z1019⟩,Z1715,Z2363⟩,⟨⟨Z428,Z3415,Z428,Z428⟩,⟨(R Z1210 u84 84),Z4103,(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z1849,Z2467⟩,⟨⟨(R Z627 u69 69),Z3749,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u76 Z1413 76),(R u71 Z2004 71),Z2675⟩,⟨⟨(R u1 Z800 1),Z3947,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1563,Z2250,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3247,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1056 u69 69),Z4051,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1744,Z2383⟩,⟨⟨Z472,Z3495,Z472,Z472⟩,⟨Z1277,Z4121,Z1277,Z1277⟩,Z1890,Z2486⟩,⟨⟨(R u70 Z664 70),Z3866,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1452 u61 61) u157 157),(R u57 Z2067 57),Z2710⟩,⟨⟨Z856,Z3963,Z856,Z856⟩,Z1586,Z2266,(R u120 Z2895 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3052,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,Z3987,Z905,Z905⟩,Z1636,Z2330⟩,⟨⟨(R u71 Z311 71),(R u120 Z3308 120),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1110,Z4072,Z1110,Z1110⟩,Z1789,Z2412⟩,⟨⟨(R u76 Z556 76),Z3603,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨Z1336,Z4144,Z1336,Z1336⟩,(R u70 Z1941 70),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z706 7),Z3915,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1513,Z2154,(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u125 (R u121 Z3144 121) 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z954,Z4003,Z954,Z954⟩,(R u65 Z1673 65),Z2351⟩,⟨⟨(R u1 Z376 1),Z3375,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1150 71),(R Z4090 u32 32),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1826,Z2434⟩,⟨⟨Z590,Z3666,Z590,Z590⟩,⟨Z1377,Z4166,Z1377,Z1377⟩,(R u7 Z1976 7),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z769,Z3933,Z769,Z769⟩,Z1533,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2819⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u125 Z3194 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1028 u5 5),(R Z4038 u84 84),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1721,Z2368⟩,⟨⟨(R Z443 u12 12),Z3425,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u57 Z1226 57),Z4107,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1860,Z2471⟩,⟨⟨Z633,Z3769,Z633,Z633⟩,(R Z1423 u84 84),Z2022,Z2681⟩,⟨⟨(R u1 Z808 1),Z3951,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1567,Z2254,Z2843⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3257,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1067 6),Z4055,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1749,Z2387⟩,⟨⟨Z493,Z3505,Z493,Z493⟩,⟨(R (R Z1293 u58 58) u154 154),Z4125,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,(R Z1903 u69 69),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z673 70),Z3897,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1475 u89 89),(R u57 Z2076 57),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z866,Z3967,Z866,Z866⟩,Z1617,Z2270,(R u120 Z2899 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3099 u122 122) u123 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z919,Z3991,Z919,Z919⟩,Z1640,Z2334⟩,⟨⟨Z315,Z3317,Z315,Z315⟩,⟨(R u7 Z1122 7),(R Z4077 u32 32),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1797,Z2416⟩,⟨⟨(R u76 Z563 76),Z3611,(R u76 Z563 76),(R u76 Z563 76)⟩,⟨(R (R Z1346 u59 59) u155 155),Z4148,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,(R u70 Z1949 70),Z2586⟩,⟨⟨(R u71 Z721 71),Z3919,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1518,(R (R Z2164 u105 105) u122 122),Z2784⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u125 Z3155 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z974 u52 52) u148 148),Z4009,(R (R Z974 u52 52) u148 148),(R (R Z974 u52 52) u148 148)⟩,Z1695,Z2355⟩,⟨⟨(R u1 Z383 1),Z3382,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1156 71),(R Z4094 u32 32),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1836,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z602 u5 5),Z3690,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1396 u12 12) u32 32),(R u71 Z1991 71),Z2630⟩,⟨⟨(R u76 Z777 76),Z3937,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1547,Z2201,Z2824⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3231,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1037,(R Z4042 u84 84),Z1037,Z1037⟩,Z1727,Z2374⟩,⟨⟨(R u76 Z451 76),Z3445,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u57 Z1234 57),Z4112,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1875 u5 5),Z2475⟩,⟨⟨(R u6 Z642 6),Z3817,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1431,Z2042,(R u120 Z2690 120)⟩,⟨⟨(R u65 Z824 65),Z3955,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1573,(R u76 Z2258 76),Z2858⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3296,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1076 6),Z4060,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1760,Z2392⟩,⟨⟨(R u76 Z503 76),Z3524,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨Z1309,Z4130,Z1309,Z1309⟩,(R u6 Z1914 6),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z679 70),Z3901,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1488,(R u57 Z2083 57),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z876,Z3973,Z876,Z876⟩,Z1621,Z2281,(R u120 Z2903 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3103 u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z937,Z3995,Z937,Z937⟩,(R u1 Z1650 1),Z2339⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3321,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1129 7),Z4081,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1803,Z2421⟩,⟨⟨(R u76 Z569 76),Z3635,(R u76 Z569 76),(R u76 Z569 76)⟩,⟨Z1356,Z4153,Z1356,Z1356⟩,Z1958,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z729 71),Z3923,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1523,(R (R Z2168 u105 105) u122 122),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1004,Z4013,Z1004,Z1004⟩,Z1704,Z2359⟩,⟨⟨(R u65 Z399 65),Z3388,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1191,(R Z4099 u32 32),Z1191,Z1191⟩,Z1842,Z2462⟩,⟨⟨Z612,Z3706,Z612,Z612⟩,Z1405,(R u71 Z1999 71),(R Z2643 u113 113)⟩,⟨⟨Z789,Z3941,Z789,Z789⟩,Z1553,(R (R Z2219 u105 105) u123 123),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3235 u61 61) u64 64) u191 191),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1051 u69 69),(R Z4047 u84 84),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1736,Z2379⟩,⟨⟨(R u76 Z459 76),Z3472,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨Z1271,Z4116,Z1271,Z1271⟩,Z1883,Z2482⟩,⟨⟨(R u6 Z651 6),Z3823,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1440,(R u120 Z2049 120),Z2703⟩,⟨⟨Z846,Z3959,Z846,Z846⟩,Z1582,(R u76 Z2262 76),(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3300,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1091 70),(R Z4064 u32 32),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1774,Z2396⟩,⟨⟨(R u76 Z510 76),Z3555,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4134,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1921 6),Z2541⟩,⟨⟨(R u7 Z691 7),Z3907,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1500,Z2124,Z2759⟩,⟨⟨(R Z892 u84 84),Z3977,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1625,(R (R Z2300 u61 61) u173 173),(R u120 Z2908 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458783 ok2458783)
