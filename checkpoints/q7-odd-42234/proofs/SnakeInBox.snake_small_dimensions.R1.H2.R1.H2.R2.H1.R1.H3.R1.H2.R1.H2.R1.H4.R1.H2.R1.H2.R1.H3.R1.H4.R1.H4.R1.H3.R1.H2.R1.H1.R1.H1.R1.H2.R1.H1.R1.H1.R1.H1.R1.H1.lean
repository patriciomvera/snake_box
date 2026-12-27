import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s974528 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16644087928) (lf 286739) (lf 286739)) (lf 91880723694654925561987088) (lf 62128917192781) (lf 140203773485231)) (node (node (lf 46732801187861) (lf 117659019165736) (lf 46732801187861) (lf 46732801187861)) (lf 106115288719513) (lf 136903761928345) (lf 139654621692096)) (node (node (lf 6375596055) (lf 139652204838996) (lf 6375596055) (lf 6375596055)) (lf 69823350956079) (lf 15101321437) (lf 3178801)) (node (lf 1384489) (lf 127008023060679) (lf 8855486620552901755048) (lf 3457381))) (node (node (node (lf 581639) (lf 13422878792) (lf 581639) (lf 581639)) (lf 1387139475112755220) (lf 186923151433796) (lf 16175145137)) (node (node (lf 84022336846697872777953286) (lf 131953475846196) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 9150449853405433594024) (lf 999920078253801626) (lf 3383707)) (node (node (lf 35736342732825) (lf 136354743648356) (lf 35736342732825) (lf 35736342732825)) (lf 1581121) (lf 130307766132963) (lf 3375425)) (node (lf 8560118005452542083208) (lf 128107668906181) (lf 1071986469458493610) (lf 3457393))) (node (node (node (lf 1286277) (lf 17046683655) (lf 1286277) (lf 1286277)) (lf 105015642742935) (lf 188022797295686) (lf 136904768684216)) (node (node (lf 10330428900450345582600) (lf 117660227125306) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 855787295844221082) (lf 121510733455565) (lf 3293455)) (node (lf 55528357404707) (lf 55530236715075) (lf 1612349146650951718) (lf 3424585)) (node (lf 11611234469) (lf 6241787981) (lf 68726792429613) (lf 3441021))) (node (node (node (lf 270353) (lf 98966247473176) (lf 270353) (lf 270353)) (lf 66524279136281) (lf 119311441764505) (lf 1720444884026638398)) (node (node (lf 2214830101) (lf 12885917760) (lf 2214830101) (lf 2214830101)) (lf 95509714830349899919622172) (lf 140202699612375) (lf 3211553)) (node (lf 30239321546787) (lf 1026937276696404100) (lf 132506789404841) (lf 3424599)) (node (lf 91277957943850287122169894) (lf 6375989319) (lf 62129856897103) (lf 12214902838)))) (node (node (node (node (lf 73733) (lf 17046741118) (lf 73733) (lf 73733)) (lf 132504104607913) (lf 101553901350691461298487312) (lf 1974385)) (node (node (lf 117110136316053) (lf 128654135607336) (lf 117110136316053) (lf 117110136316053)) (lf 136901614297241) (lf 9150593986187843141784) (lf 3162371)) (node (node (lf 12819112095) (lf 131955757547606) (lf 12819112095) (lf 12819112095)) (lf 106115691405495) (lf 15101272225) (lf 3424565)) (node (lf 26940786647049) (lf 1035945575865442438) (lf 1925227) (lf 3424615))) (node (node (node (lf 1630343) (lf 15033491552) (lf 1630343) (lf 1630343)) (lf 846777897163571364) (lf 121510599237829) (lf 1728691)) (node (node (lf 118209782161559) (lf 109963377180726) (lf 118209782161559) (lf 118209782161559)) (lf 1531963) (lf 53332555817045) (lf 3260681)) (node (node (lf 87046200935750735069642768) (lf 131956831289446) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 11806208975238779568176) (lf 130307766132901) (lf 3506497)) (node (lf 129205167055019) (lf 8560226109437932765320) (lf 62129722712165) (lf 3252619))) (node (node (node (lf 1679517) (lf 12214255633) (lf 1679517) (lf 1679517)) (lf 855785096552431766) (lf 119311441748119) (lf 1024059)) (node (node (lf 119307280490633) (lf 131953878499386) (lf 119307280490633) (lf 119307280490633)) (lf 1548349) (lf 1826911) (lf 3195157)) (node (lf 55528894308389) (lf 46734412161093) (lf 131407143297191) (lf 3195211)) (node (lf 12685025453) (lf 7315628109) (lf 132507057873101) (lf 3441023))) (node (node (node (lf 1319057) (lf 123155503644696) (lf 1319057) (lf 1319057)) (lf 31339638497305) (lf 136903762043081) (lf 140203773386943)) (node (node (lf 6241624093) (lf 123158724870216) (lf 6241624093) (lf 6241624093)) (lf 106115557187741) (lf 140202699579599) (lf 3195173)) (node (lf 56628540153895) (lf 47833655337027) (lf 136905372803301) (lf 3195229)) (node (lf 12819226795) (lf 14027448519) (lf 61030076833839) (lf 13422862408)))) (node (node (node (node (lf 1122437) (lf 10201653272) (lf 1122437) (lf 1122437)) (lf 12282405043) (lf 8265082710607389065360) (lf 1657386792662171728)) (node (node (lf 954862087519248516) (lf 100067638165556) (lf 954862087519248516) (lf 954862087519248516)) (lf 101716973658265) (lf 122610379350219) (lf 3227907)) (node (node (lf 14966579355) (lf 126458870415456) (lf 14966579355) (lf 14966579355)) (lf 140200686117023) (lf 15772475619) (lf 3359031)) (node (lf 10920724719606218129416) (lf 12101424440460528091144) (lf 131407546245323) (lf 3195245))) (node (node (node (lf 79791760533807327459983364) (lf 15436144742) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 846777897163456660) (lf 990910679573217476) (lf 25233924152)) (node (node (lf 963870386419851398) (lf 125356540198966) (lf 963870386419851398) (lf 963870386419851398)) (lf 103916399648939) (lf 68725987057749) (lf 3244301)) (node (node (lf 7084274890716363292816) (lf 136355146301546) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11806208974138999439392) (lf 1044961022799544484) (lf 3178821)) (node (lf 1417261) (lf 12175328519692063703115) (lf 68726792478821) (lf 3449251))) (node (node (node (lf 1302663) (lf 15033171985) (lf 1302663) (lf 1302663)) (lf 31339772813353) (lf 999917878962176198) (lf 876635)) (node (node (lf 7969822186296669536392) (lf 116561118134336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35738221977645) (lf 53332690001951) (lf 3277079)) (node (lf 125906229469349) (lf 97926090784102505085681668) (lf 1071984270166769830) (lf 3375445)) (node (lf 15906349229) (lf 14832771277) (lf 132507057823949) (lf 1089553))) (node (node (node (lf 1234000593027235859) (lf 10201563160) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 66524816023593) (lf 136904298930389) (lf 17114800321)) (node (node (lf 14832378013) (lf 131954818023496) (lf 14832378013) (lf 14832378013)) (lf 864795044787683484) (lf 53332690051153) (lf 3309863)) (node (lf 88858040197222780681601030) (lf 47834057990211) (lf 136904835899561) (lf 3440993)) (node (lf 16040583343) (lf 16040714443) (lf 140203907735787) (lf 15033475168)))) (node (node (node (node (lf 1105927) (lf 12214919222) (lf 1105927) (lf 1105927)) (lf 31339638464533) (lf 14698602707) (lf 16175194345)) (node (node (lf 47830836387863) (lf 123157382692916) (lf 47830836387863) (lf 47830836387863)) (lf 136902151184553) (lf 122610245066907) (lf 3449251)) (node (node (lf 8191210140627843104918) (lf 139653010145376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551866543) (lf 195720318328900) (lf 3178813)) (node (lf 128105521160357) (lf 128106595147973) (lf 131407411765419) (lf 3342703))) (node (node (node (lf 7379382255801213173892) (lf 16107233392) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1396149973103861782) (lf 990909030104334484) (lf 16712016089)) (node (node (lf 18143619768329) (lf 136351656640566) (lf 18143619768329) (lf 18143619768329)) (lf 105015911276699) (lf 68725718556749) (lf 3162383)) (node (node (lf 1351717) (lf 139654083887216) (lf 1351717) (lf 1351717)) (lf 4765294659) (lf 196819964190790) (lf 3227975)) (node (lf 7315267629) (lf 119860593524939) (lf 62129722662957) (lf 3187075))) (node (node (node (lf 1695903) (lf 16107044881) (lf 1695903) (lf 1695903)) (lf 35737953558553) (lf 999917328870719638) (lf 8389500989)) (node (node (lf 120409073885339) (lf 126456722931776) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311901) (lf 140202833862871) (lf 3490073)) (node (lf 1026919682362613892) (lf 125908377215173) (lf 128108608659657) (lf 3490133)) (node (lf 7449485359) (lf 1695823) (lf 1080994218401956012) (lf 11275378728))) (node (node (node (lf 46732801122323) (lf 102265856147496) (lf 46732801122323) (lf 46732801122323)) (lf 101717107974313) (lf 136903762026649) (lf 16712081633)) (node (node (lf 1302559) (lf 125358553464916) (lf 1302559) (lf 1302559)) (lf 35738356244535) (lf 1585320401457348688) (lf 3457321)) (node (lf 127005875314855) (lf 98531217785703672605851654) (lf 132506789159081) (lf 3539297)) (node (lf 62126769446959) (lf 1712209) (lf 140203907735727) (lf 15704342533))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1015813) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 91882494582086001678942224) (lf 62128917192777) (lf 140203773452495)) (node (node (lf 83417800140907063963435012) (lf 123156577386536) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 136902151184567) (lf 9150593986187843240136) (lf 139654621561024)) (node (node (lf 6375858207) (lf 123159664394326) (lf 6375858207) (lf 6375858207)) (lf 69823216672815) (lf 15101321433) (lf 3211569)) (node (lf 26940786663461) (lf 127008023109831) (lf 9150634525732254580904) (lf 3539301))) (node (node (node (lf 1122439) (lf 14228185172) (lf 1122439) (lf 1122439)) (lf 1387141674136010772) (lf 186923151433748) (lf 8892402629997261095088)) (node (node (lf 84023517438318590189256710) (lf 12080611380) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 9150449853405433594008) (lf 990912328639266970) (lf 3178761)) (node (node (lf 53330676293661) (lf 15301836900) (lf 53330676293661) (lf 53330676293661)) (lf 35738356260913) (lf 128108474425541) (lf 3408193)) (node (lf 8560118009301034123400) (lf 128106595131529) (lf 1062978719843958954) (lf 3482023))) (node (node (node (lf 1417349) (lf 17046757502) (lf 1417349) (lf 1417349)) (lf 855785096552530086) (lf 188022797295638) (lf 1040509)) (node (node (lf 88520954929301) (lf 125356808634426) (lf 88520954929301) (lf 88520954929301)) (lf 855787295844155546) (lf 121510733455517) (lf 3326223)) (node (lf 55528894275619) (lf 46734412128323) (lf 131407277777123) (lf 3457353)) (node (lf 12684992683) (lf 7315529805) (lf 110016382146554406048989228) (lf 3506557))) (node (node (node (lf 401425) (lf 100065759117336) (lf 401425) (lf 401425)) (lf 35737953542185) (lf 123709622509769) (lf 17114718431)) (node (node (lf 6241394717) (lf 139650862661696) (lf 6241394717) (lf 6241394717)) (lf 95509714816837451367415836) (lf 122610245099679) (lf 3244321)) (node (lf 56627600613411) (lf 1026937276964839556) (lf 136904835915977) (lf 3473751)) (node (lf 11879702695) (lf 7449731143) (lf 62129856897071) (lf 12483338298)))) (node (node (node (node (lf 172037) (lf 1105937) (lf 172037) (lf 172037)) (lf 7084346957107568115856) (lf 132505178595529) (lf 62129856946257)) (node (node (lf 117110136348821) (lf 131952670539816) (lf 117110136348821) (lf 117110136348821)) (lf 106115288703145) (lf 9150593986187708924056) (lf 3187075)) (node (node (lf 14966595743) (lf 14362312790) (lf 14966595743) (lf 14966595743)) (lf 140200686117051) (lf 8302034753247350751392) (lf 3473717)) (node (lf 10920724719606218145828) (lf 1646665) (lf 7449976939) (lf 3457383))) (node (node (node (lf 1122313) (lf 15301640199) (lf 1122313) (lf 1122313)) (lf 846777897163571348) (lf 121510599237781) (lf 15168323762)) (node (node (lf 118209782210711) (lf 116560447045686) (lf 118209782210711) (lf 118209782210711)) (lf 105016045559987) (lf 68725987057755) (lf 3326217)) (node (node (lf 106113677910169) (lf 15436054630) (lf 106113677910169) (lf 106113677910169)) (lf 11806208975238779568160) (lf 128108474179749) (lf 3522881)) (node (lf 102266259734699) (lf 8560262138234951729288) (lf 68727060930667) (lf 3375481))) (node (node (node (lf 1679533) (lf 12885426193) (lf 1679533) (lf 1679533)) (lf 855784546461073558) (lf 122610110881991) (lf 1040491)) (node (node (lf 6789122479188201341064) (lf 136351925076026) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35738222026805) (lf 53332690034775) (lf 3227925)) (node (lf 55528894341157) (lf 55530505183301) (lf 1071984270166999238) (lf 3178833)) (node (lf 15906250925) (lf 14027432139) (lf 132507057873069) (lf 1105925))) (node (node (node (lf 1450129) (lf 126454038577176) (lf 1450129) (lf 1450129)) (lf 66524279119913) (lf 119311441666201) (lf 140203706269886)) (node (node (lf 10537361557) (lf 125357748158536) (lf 10537361557) (lf 10537361557)) (lf 103916399665325) (lf 140202699579551) (lf 3326245)) (node (lf 56628003266595) (lf 56629748359235) (lf 132506789388489) (lf 3318163)) (node (lf 16040452267) (lf 14966989007) (lf 69826438291503) (lf 14228168788)))) (node (node (node (node (lf 1220741) (lf 11275395112) (lf 1220741) (lf 1220741)) (lf 12550840499) (lf 8855446076609906966672) (lf 1657386792662171696)) (node (node (lf 1237015) (lf 105565196386356) (lf 1237015) (lf 1237015)) (lf 136901614280873) (lf 122610379350171) (lf 3326211)) (node (node (lf 12819095703) (lf 128657893703776) (lf 12819095703) (lf 12819095703)) (lf 105015911309487) (lf 128658297356515) (lf 3408183)) (node (lf 128104447402149) (lf 1477220814650114056) (lf 131407546245291) (lf 3309933))) (node (node (node (lf 79791760605864921497911300) (lf 15704342535) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1499191) (lf 8117540287063797563540) (lf 25233924152)) (node (node (lf 1253401) (lf 126456051843126) (lf 1253401) (lf 1253401)) (lf 103916399648923) (lf 53332555767837) (lf 3260685)) (node (node (lf 8265006124671624773776) (lf 15704490090) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12953559225) (lf 1062975421309026468) (lf 3195205)) (node (lf 7315234859) (lf 120410416455883) (lf 59930565189709) (lf 3473785))) (node (node (node (lf 1433735) (lf 15301640209) (lf 1433735) (lf 1433735)) (lf 31339772813337) (lf 999917878962176150) (lf 876603)) (node (node (lf 7969822190145161576584) (lf 117660629778496) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35738221977629) (lf 69825364418591) (lf 3375385)) (node (lf 125906229502117) (lf 97926681079912863791333380) (lf 1071983720075411622) (lf 3391829)) (node (lf 8707709976289488486564) (lf 14832738501) (lf 132507057823917) (lf 1187973))) (node (node (node (lf 1220629) (lf 139648178307096) (lf 1220629) (lf 1220629)) (lf 66524816023577) (lf 123709622493337) (lf 17114734817)) (node (node (lf 12684861589) (lf 13422788680) (lf 12684861589) (lf 12684861589)) (lf 864795044787617948) (lf 53332690051105) (lf 3375401)) (node (lf 88859811084653856798556166) (lf 56630687883331) (lf 128108474212521) (lf 3473761)) (node (lf 1450033) (lf 14966972615) (lf 132507192090799) (lf 15301640197)))) (node (node (node (node (lf 73735) (lf 12483354682) (lf 73735) (lf 73735)) (lf 33538661720085) (lf 119861130461395) (lf 132507192074417)) (node (node (lf 47832447000599) (lf 125356405981236) (lf 47832447000599) (lf 47832447000599)) (lf 136902151184537) (lf 122610245001371) (lf 3482023)) (node (node (lf 1318945) (lf 126459138850916) (lf 1318945) (lf 1318945)) (lf 140200551866527) (lf 195720318328868) (lf 3277117)) (node (lf 128104447385737) (lf 128107668906183) (lf 129207851638955) (lf 3375473))) (node (node (node (lf 7379454313395251101828) (lf 16644104312) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1396146674501730326) (lf 990910679573102740) (lf 16712016057)) (node (node (lf 10330428900450345598996) (lf 12214829110) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 105015911211163) (lf 68725718556701) (lf 3211535)) (node (node (lf 29139809902627) (lf 16644014200) (lf 29139809902627) (lf 29139809902627)) (lf 1450199766641705027) (lf 196819964190758) (lf 3260743)) (node (lf 4094009381) (lf 128656686547147) (lf 68727060930637) (lf 3219847))) (node (node (node (lf 1695919) (lf 1015825) (lf 1695919) (lf 1695919)) (lf 66524816023607) (lf 123709622509781) (lf 68726792364093)) (node (node (lf 120409073901723) (lf 128655746220096) (lf 120409073901723) (lf 120409073901723)) (lf 68723570810925) (lf 140202833862863) (lf 3522841)) (node (lf 1026919682631049348) (lf 125908377247941) (lf 128108608659625) (lf 3539285)) (node (lf 4228243495) (lf 5436465223) (lf 1957999) (lf 12080021509))) (node (node (node (lf 29139004497941) (lf 105564391079976) (lf 29139004497941) (lf 29139004497941)) (lf 101717107974297) (lf 136904298930377) (lf 16711950529)) (node (node (lf 2214846487) (lf 126458065109076) (lf 2214846487) (lf 2214846487)) (lf 35738356211759) (lf 1585320401457348640) (lf 3506473)) (node (lf 127005875364007) (lf 98531217821735768159698950) (lf 136904835670185) (lf 3375461)) (node (lf 35737416605737) (lf 53331750412361) (lf 140203773485287) (lf 15704563818))))) (node (node (node (node (node (lf 1097860) (lf 1089660) (lf 1097860) (lf 1097860)) (lf 106114751766697) (lf 101553310987325458780586000) (lf 140203773452463)) (node (node (lf 83418980732527781374738436) (lf 125355600674856) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 101717107875993) (lf 9150593986187843240088) (lf 139654084690112)) (node (node (lf 10805829787) (lf 125358687682646) (lf 10805829787) (lf 10805829787)) (lf 96114251527134608856825886) (lf 15101304993) (lf 3375413)) (node (lf 22542605918217) (lf 963883583378350214) (lf 9150666052579047833768) (lf 3359079))) (node (node (node (lf 1237127) (lf 14362402902) (lf 1237127) (lf 1237127)) (lf 11363464596172608667668) (lf 186922681532436) (lf 1859795)) (node (node (lf 100615985504407) (lf 139650057355316) (lf 100615985504407) (lf 100615985504407)) (lf 9150449853405433495704) (lf 999919527894007962) (lf 3211529)) (node (node (lf 53330676293657) (lf 139653278580836) (lf 53330676293657) (lf 53330676293657)) (lf 35738356260897) (lf 130307497681093) (lf 3440961)) (node (lf 8560118009301034107016) (lf 8560262142083443769540) (lf 1071985919098699946) (lf 3506545))) (node (node (node (lf 1679493) (lf 10200743953) (lf 1679493) (lf 1679493)) (lf 855785096552530070) (lf 188022327394326) (lf 1024107)) (node (node (lf 119307817394327) (lf 126456320278586) (lf 119307817394327) (lf 119307817394327)) (lf 846779546229620890) (lf 1008927827197264028) (lf 3522835)) (node (lf 29140078370853) (lf 55530505150531) (lf 128108608643239) (lf 3490121)) (node (lf 15906218155) (lf 6241755205) (lf 110016824868412175078228012) (lf 3539325))) (node (node (node (lf 663569) (lf 105563317338136) (lf 663569) (lf 663569)) (lf 35737953542169) (lf 136904298930391) (lf 17114718399)) (node (node (lf 4093878293) (lf 116561655005256) (lf 4093878293) (lf 4093878293)) (lf 106115557187765) (lf 140202699612367) (lf 3277089)) (node (lf 30239724216359) (lf 8412670172896167501956) (lf 136904835915945) (lf 3490135)) (node (lf 12819243183) (lf 7449862223) (lf 69826438324327) (lf 12885426181)))) (node (node (node (node (lf 303109) (lf 1187975) (lf 303109) (lf 303109)) (lf 8855301943827497320592) (lf 132505178579145) (lf 62129856946225)) (node (node (lf 810733705035423876) (lf 11275305000) (lf 810733705035423876) (lf 810733705035423876)) (lf 106115288703129) (lf 1794139) (lf 3195139)) (node (node (lf 10671579287) (lf 139652339056726) (lf 10671579287) (lf 10671579287)) (lf 106115691372703) (lf 15504023779) (lf 3506485)) (node (lf 10920724715757726105608) (lf 40136939708425) (lf 61030211084363) (lf 3506535))) (node (node (node (lf 40134926082057) (lf 15301927012) (lf 40134926082057) (lf 40134926082057)) (lf 828761849185206420) (lf 119311307415701) (lf 2039929)) (node (node (lf 819742003801809030) (lf 117659958689846) (lf 819742003801809030) (lf 819742003801809030)) (lf 105016045559979) (lf 68725718605909) (lf 3178765)) (node (node (lf 123705863954585) (lf 139653412798566) (lf 123705863954585) (lf 123705863954585)) (lf 11806208975238779502624) (lf 1062977070778040516) (lf 3547567)) (node (lf 128654538801323) (lf 8560262142083443769480) (lf 62129722712141) (lf 3408249))) (node (node (node (lf 918828892453732484) (lf 13422362641) (lf 918828892453732484) (lf 918828892453732484)) (lf 1515577) (lf 122610110881943) (lf 1040475)) (node (node (lf 7969714099905612644488) (lf 12483264570) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723839311931) (lf 53332690001999) (lf 3277077)) (node (lf 88255274378863047984037892) (lf 55531042054213) (lf 1071984270166999206) (lf 3211601)) (node (lf 12684992677) (lf 13758980293) (lf 130307900350669) (lf 1089543))) (node (node (node (lf 1712273) (lf 128653061865496) (lf 1712273) (lf 1712273)) (lf 66524279119897) (lf 136903762043033) (lf 17114800369)) (node (node (lf 14832345243) (lf 126457259802696) (lf 14832345243) (lf 14832345243)) (lf 103916399665309) (lf 9371954918370892693662) (lf 3211559)) (node (lf 56628540137507) (lf 47834058006599) (lf 132506789388457) (lf 3375457)) (node (lf 12819226791) (lf 13893198023) (lf 110621361578709332567638062) (lf 14362386518)))) (node (node (node (node (lf 1351813) (lf 12080021511) (lf 1351813) (lf 1351813)) (lf 12550856883) (lf 14430150867) (lf 1657386792661942320)) (node (node (lf 30238247673875) (lf 109963242962996) (lf 30238247673875) (lf 30238247673875)) (lf 136901614280857) (lf 121510733373595) (lf 3350935)) (node (node (lf 14966579351) (lf 131956428636256) (lf 14966579351) (lf 14966579351)) (lf 105015911309471) (lf 1876069) (lf 3424567)) (node (lf 128104984289447) (lf 1477224663142154248) (lf 130307900137643) (lf 3342701))) (node (node (node (lf 110512261243017) (lf 15704580202) (lf 110512261243017) (lf 110512261243017)) (lf 34638307581975) (lf 990910679573217428) (lf 25233924152)) (node (node (lf 18143619768341) (lf 128655075131446) (lf 18143619768341) (lf 18143619768341)) (lf 103916399583387) (lf 68725987057741) (lf 3293453)) (node (node (lf 2617548835) (lf 139653681234026) (lf 2617548835) (lf 2617548835)) (lf 12953559201) (lf 1062977070777794724) (lf 3227973)) (node (lf 3288703013) (lf 129207314784459) (lf 59930565189677) (lf 3506553))) (node (node (node (lf 1695879) (lf 15435874321) (lf 1695879) (lf 1695879)) (lf 66524279136309) (lf 972895731106496662) (lf 745531)) (node (node (lf 7969822190145161560200) (lf 123158187999296) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723839311925) (lf 123710025195735) (lf 3408153)) (node (lf 810742502202318980) (lf 117111747322053) (lf 132506789404901) (lf 3424597)) (node (lf 3288719399) (lf 15906480325) (lf 1080994218402152652) (lf 10200743941))) (node (node (node (lf 29138736029715) (lf 98967321215016) (lf 29138736029715) (lf 29138736029715)) (lf 66524279021593) (lf 136903762026697) (lf 17114734785)) (node (node (lf 14832345237) (lf 139651399532616) (lf 14832345237) (lf 14832345237)) (lf 864795044384964764) (lf 53332689952801) (lf 3408169)) (node (lf 100617059377319) (lf 56630687948871) (lf 136905372803273) (lf 3490145)) (node (lf 35737416622121) (lf 16040714439) (lf 140203907735783) (lf 15301910628)))) (node (node (node (node (lf 188423) (lf 12885426183) (lf 188423) (lf 188423)) (lf 1387141674337476644) (lf 1744981) (lf 16175177961)) (node (node (lf 47832446984211) (lf 126455917625396) (lf 47832446984211) (lf 47832446984211)) (lf 136901614182553) (lf 999920078253867210) (lf 3514795)) (node (node (lf 35736342749209) (lf 128658162139236) (lf 35736342749209) (lf 35736342749209)) (lf 140200551833775) (lf 195719848296484) (lf 3277119)) (node (lf 6789194545579406164104) (lf 119311039013061) (lf 1071986469458690250) (lf 3408241))) (node (node (node (lf 368669) (lf 1015815) (lf 368669) (lf 368669)) (lf 11437260579666835849238) (lf 1761367) (lf 16711884985)) (node (node (lf 10330428896601853558792) (lf 139650191573046) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 102816351084699) (lf 105181121531399715726917660) (lf 3244303)) (node (node (lf 55528088969251) (lf 139654620758136) (lf 55528088969251) (lf 55528088969251)) (lf 1613893) (lf 196819494158374) (lf 3375433)) (node (lf 7315234853) (lf 7315497035) (lf 68727060930605) (lf 3391869))) (node (node (node (lf 927837191354318982) (lf 17046683665) (lf 927837191354318982) (lf 927837191354318982)) (lf 31339772715033) (lf 119311441764553) (lf 1711436585126035516)) (node (node (lf 102265185861787) (lf 131954281152576) (lf 102265185861787) (lf 102265185861787)) (lf 68723570810909) (lf 140202833862815) (lf 3195163)) (node (lf 1368103) (lf 954875284611965060) (lf 136905372803303) (lf 3359063)) (node (lf 7449468967) (lf 6376005711) (lf 62129856929895) (lf 12080685108))) (node (node (node (lf 46731190542357) (lf 109962437656616) (lf 46731190542357) (lf 46731190542357)) (lf 136901614297269) (lf 123709622395033) (lf 16175079617)) (node (node (lf 4228128799) (lf 128657088397396) (lf 4228128799) (lf 4228128799)) (lf 35738356211743) (lf 1585320401457250336) (lf 3522857)) (node (lf 1035923583082487942) (lf 118211393167559) (lf 9150666052579048063176) (lf 3391845)) (node (lf 62126769446957) (lf 62128917192783) (lf 131407411994831) (lf 16107044869))))) (node (node (node (node (node (lf 1089541) (lf 17046683653) (lf 1089541) (lf 1089541)) (lf 132503030833321) (lf 101553901283135817486237712) (lf 9372026984762097385646)) (node (node (lf 99516339658901) (lf 126455112319016) (lf 99516339658901) (lf 99516339658901)) (lf 136901614297257) (lf 9150562459341049888920) (lf 136355549806784)) (node (node (lf 10805829783) (lf 128657222615126) (lf 10805829783) (lf 10805829783)) (lf 96114251522628260181950494) (lf 15101272273) (lf 3391797)) (node (lf 26940786663433) (lf 1035941177416278150) (lf 9150666052578913616040) (lf 3408231))) (node (node (node (lf 1368199) (lf 14630838362) (lf 1368199) (lf 1368199)) (lf 6936804533563976614036) (lf 1531274456545656852) (lf 1859763)) (node (node (lf 118208171548823) (lf 105565330604086) (lf 118208171548823) (lf 118208171548823)) (lf 9150449853405299277976) (lf 1810525) (lf 3227913)) (node (node (lf 87045020344130017658339344) (lf 128658296356966) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356162593) (lf 130307766132933) (lf 3473729)) (node (lf 129205167038635) (lf 7969930299079227113608) (lf 1941613) (lf 3539313))) (node (node (node (lf 1417373) (lf 12080021521) (lf 1417373) (lf 1417373)) (lf 828762948696850582) (lf 1540282755446259734) (lf 1024091)) (node (node (lf 119309428007063) (lf 128655343566906) (lf 119309428007063) (lf 119309428007063)) (lf 855786745484361882) (lf 1008927826794610844) (lf 3178773)) (node (lf 55528357437477) (lf 55531042021443) (lf 131407277777063) (lf 3162443)) (node (lf 11879686309) (lf 7315497029) (lf 132507057873125) (lf 3383707))) (node (node (node (lf 1187977) (lf 117657945423896) (lf 1187977) (lf 1187977)) (lf 66524816023605) (lf 123709622509721) (lf 17114587327)) (node (node (lf 6241361941) (lf 117661166649416) (lf 6241361941) (lf 6241361941)) (lf 106115557187757) (lf 140202699612319) (lf 3391779)) (node (lf 56628003282983) (lf 1630279) (lf 128108608430249) (lf 3539287)) (node (lf 11745452199) (lf 14027448523) (lf 61030076833871) (lf 12885991488)))) (node (node (node (node (lf 565253) (lf 10200743943) (lf 565253) (lf 565253)) (lf 8855301943827497287824) (lf 132506252353737) (lf 62129722499121)) (node (node (lf 954848893111279748) (lf 139649252048936) (lf 954848893111279748) (lf 954848893111279748)) (lf 136902151184565) (lf 122610379350227) (lf 3219847)) (node (node (lf 12819095707) (lf 125359358771296) (lf 12819095707) (lf 12819095707)) (lf 140200686117047) (lf 15772459235) (lf 3522869)) (node (lf 10920724719606218145800) (lf 1477224663142154308) (lf 7315742763) (lf 3539303))) (node (node (node (lf 79790579942186610048679940) (lf 15435874311) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 846776247694688404) (lf 121510330671253) (lf 3080313)) (node (node (lf 963857191877664902) (lf 123157516910646) (lf 963857191877664902) (lf 963857191877664902)) (lf 105016045559963) (lf 53332555767885) (lf 3195149)) (node (node (lf 123708011454617) (lf 131957099724906) (lf 123708011454617) (lf 123708011454617)) (lf 11806208975238511067168) (lf 1062977070778040484) (lf 3490115)) (node (lf 128655344124075) (lf 8560262142083443753096) (lf 62129722712109) (lf 3424633))) (node (node (node (lf 9961593105864873607174) (lf 14362001425) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737953558581) (lf 118211661586583) (lf 1040443)) (node (node (lf 7969822190145161576596) (lf 109964048269376) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723570860085) (lf 69825498701911) (lf 3211543)) (node (lf 99517413531813) (lf 55531042086981) (lf 1044962122311188646) (lf 3342673)) (node (lf 15906218149) (lf 14027432133) (lf 130307900350637) (lf 1106053))) (node (node (node (lf 1543675923) (lf 131951596797976) (lf 1543675923) (lf 1543675923)) (lf 35737953443865) (lf 123709622493385) (lf 17114800353)) (node (node (lf 10805813397) (lf 128656283091016) (lf 10805813397) (lf 10805813397)) (lf 864795044787683500) (lf 1843297) (lf 3227943)) (node (lf 56628540203047) (lf 56630687899719) (lf 136904835899593) (lf 3408225)) (node (lf 16040452263) (lf 14966972619) (lf 132507192090855) (lf 14630821978)))) (node (node (node (node (lf 1613957) (lf 12080701492) (lf 1613957) (lf 1613957)) (lf 1482805) (lf 14698586323) (lf 1657386792527724592)) (node (node (lf 47830433718291) (lf 117659824472116) (lf 47830433718291) (lf 47830433718291)) (lf 106115288604825) (lf 122610245066955) (lf 3416479)) (node (node (lf 14966841503) (lf 15033401440) (lf 14966841503) (lf 14966841503)) (lf 140200551866551) (lf 59930162274341) (lf 3522871)) (node (lf 128105521160359) (lf 1477224663142137864) (lf 131407411962059) (lf 3285391))) (node (node (node (lf 6198790635083801870468) (lf 16107044871) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1396149973103861798) (lf 972894631594852500) (lf 25233924152)) (node (node (lf 13745439023113) (lf 131953610063926) (lf 13745439023113) (lf 13745439023113)) (lf 105015911276715) (lf 68725987057693) (lf 3326221)) (node (node (lf 1306066984232058915) (lf 16107143280) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 12953460897) (lf 1892455) (lf 3342661)) (node (lf 4094042157) (lf 129207314800843) (lf 68727060930661) (lf 3539321))) (node (node (node (lf 1433759) (lf 15704342545) (lf 1433759) (lf 1433759)) (lf 35737953558569) (lf 999917878962077846) (lf 8389501021)) (node (node (lf 10404369013426501156891) (lf 125357211287616) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 68723839311917) (lf 140202833862875) (lf 3424537)) (node (lf 1026915284316102788) (lf 125907840344261) (lf 136904835916005) (lf 3473749)) (node (lf 4228259887) (lf 8707854109071898132676) (lf 1080994218402152620) (lf 10201636888))) (node (node (node (lf 46730922074131) (lf 100066832859176) (lf 46730922074131) (lf 46730922074131)) (lf 106115288719541) (lf 119311307448473) (lf 17114603713)) (node (node (lf 14832607389) (lf 117661971955796) (lf 14832607389) (lf 14832607389)) (lf 1564735) (lf 53332555735073) (lf 3424553)) (node (lf 127005338443943) (lf 98530627489893313900199942) (lf 136905372803241) (lf 3514795)) (node (lf 62125695688745) (lf 16040845519) (lf 140203907735759) (lf 15436128358)))) (node (node (node (node (lf 319495) (lf 12886007872) (lf 319495) (lf 319495)) (lf 1387141674337476628) (lf 51132995510293) (lf 16175145169)) (node (node (lf 47832447049751) (lf 128654940913716) (lf 47832447049751) (lf 47832447049751)) (lf 7084382990303170461848) (lf 999920078253867162) (lf 3547567)) (node (node (lf 53330676293663) (lf 131956697071716) (lf 53330676293663) (lf 53330676293663)) (lf 140200551833759) (lf 1603340847750348836) (lf 3350935)) (node (lf 8560081976655523119240) (lf 128107132035269) (lf 1071986469458690218) (lf 3441009))) (node (node (node (lf 9887797121271134814212) (lf 1106044) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 105015777091735) (lf 52232641372183) (lf 136904835801273)) (node (node (lf 10330428900450345598984) (lf 109963645616186) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 855787295844221098) (lf 123709890978005) (lf 3260687)) (node (node (lf 29140078338083) (lf 17046683772) (lf 29140078338083) (lf 29140078338083)) (lf 46734143692867) (lf 1612349146650951718) (lf 3408201)) (node (lf 7315365933) (lf 5436448837) (lf 68726792429645) (lf 3416479))) (node (node (node (lf 139273) (lf 92369177608216) (lf 139273) (lf 139273)) (lf 66524279136297) (lf 136903762043093) (lf 2089087)) (node (node (lf 119857371906203) (lf 136352327729216) (lf 119857371906203) (lf 119857371906203)) (lf 95507501207548606221221916) (lf 122610245099727) (lf 3178785)) (node (lf 25841275035683) (lf 1026932878649892996) (lf 132506789404873) (lf 3408215)) (node (lf 7449600047) (lf 7449747535) (lf 69826572574823) (lf 12214255621))) (node (node (node (lf 46732801155093) (lf 116559507521576) (lf 46732801155093) (lf 46732801155093)) (lf 106115288719529) (lf 136904298930329) (lf 139654621692128)) (node (node (lf 4228112407) (lf 14228095060) (lf 4228112407) (lf 4228112407)) (lf 69823350956087) (lf 1585320401323032608) (lf 3440943)) (node (lf 1035927981531652230) (lf 127007486189767) (lf 9150666052579048063144) (lf 3424613)) (node (lf 62126769446953) (lf 53331750395977) (lf 140203773485263) (lf 16107217008))))))
set_option maxRecDepth 524288 in
private def p974528 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8da03dc07b05ba087a35ac03f0ed61ad24ecc9d9009d1a363468002936b26d4318468f807e1a3c38149d193a20afa55ec03f06a21ac439ac7a90e69075e0eb81d5046d1cce3dd8732957700d40654ab98c4e143c0d682be956f12043204ab583820afa559c5db0cd52ac62f085e3009e2764182415b8382056a557c1510d852ab6270866a955714ec0f9815d03392aa620c862a954f0d9c552c3f9074d1e6e30887858f361e122ebc4cf0885174e3de879c8ba3174c2e845d58baa012c2eb482390461fac0024aa3809e1ae43804aa18306146a54fc17904852a761b7862f1472111a54dc38507d20fd43114a99899a13f41ed8440952f100c2ee85ab0c212a5631889970a792a4e116822901e6023a548c0170a612a3e0098017086d26660a4899914a11ee641d805c8d731ee435c499993320872546c013002e10e2545c66b15130c2c3434a87828a0b4410e4a85809e028435f87970da11e0621087810a392a0e18b824a95030ae406e4a7f82ba14f253ec1ff0c2d1d563d8875494f71e0428c477f8f621dfa36bc7b10dad1d063d8874094f3179452547178e5a1c5a53bc50f0a59166e2cd82c69317262c1c74a758b6e27fa539c2150c5528ce519859c94e305241104a6f86de1e8e220853912e61d8a3d0c7a30f4129b61b78403071d29ae31789e1084129a61b78a490eda11024d0c50d02a2156c29847598eb2268410f4a67847225d411b46bd8d7a013a532c09b14c70dbc2224a618126032a52fc4ff0eeb1ddc3ba4a5d8c7214c252dc5a90a351e2e2db85188d371d8c34d878b0a791f1e0928a3709f61db63ae876c8f371f1c3cd4a5984260b0252bc7bd0edd294e0398a5294ab0a941164a53867a10da528c1490a35293e29c897f0ea1261e4c3804e8d33292434c862e949b01fc1104a4b82d214ea524c40309f11c563d887148f131ec43c44a47829208744cc897c948b02a414080d2948701fc4fc4a418a22167251fc16d0a7525961b7834d08822594210480d901a1f4c00249f993f218ca51ec273024a18cc27d86998d321eba51dc1490a3928e63ae87aa946f026c2214a3583fe184a519c5db0a7128c6143824693c7278c28d4a2f8c6e25e428d4a2d87761292515c2730c691cae289862a8d3f1a7c3954a298806185a513c183065128961a585189447026c17c8238944305a429e4a1f8b660d3c28c498f931e1b5a50ec12100f602ea50dc0030dda1a363dd868c9433048c35dc6bb009d285e04d8444942b06ec0da83309427274c1c7495186de100c308879b0f8e2542508c2fd013e08e2507c11f05fa0cba506c07f0849282e09284fc94130b2c1954a0782ba14ea502c26705960872356c6ad007d280e0a4897c940301fc21149ff869a14624fec9e30a311a2e13686328d131a2c34449fb86de11024fcc7b5134a108a4fbc07f043d27d61a685190f0210824f9c9990a351d1e3dc874685e30f341b142ef85e2011c17749f1882e127a4f7c27f048527b61e9835c93d70f4c1b149e98a1a14c24edc269005a0302383c9db0e0d279e2af854c93cb099c31949e392f218ba3a1c7a30e8527864ce87ac93bf14442a549dd82ba091a4edc7bf0de91d863d887608ebb1f1c3ae49d98d7e1e5c38e49d786de14e24eac50f0c5526a6006800b135126c6007800b13611b0e10982e504511a5602786950d85274e3c287c70e792746313859e938310644e049bf937e0e5a3a9c7530f7e1dba3e5c7cb000e00122e8c5d100991bf634f86fc8def1ec437b494992921c224e7c5df0a7127361b7853c9397177c29d49c9861226da4e3c215062e0b024e2c00d0016002406082250e33270c36a46998d321dc236cc9c30e450b8638c82e08d3b1b6434e87b50c65270e3df87069383135422949bf8e7e1df63df877c8e431ddc36c47118e221f1c39049bd8d321eba4ddc7af0f621c924cdc57b13351b763dd86dc937316dc28d49b7842a09124dac7b312e614ea4d9c21104fa091237cc69b0df126c625884268f7b1efc3de49af801e002c21249ad882a116c26c84528d431a8438849ab930a0872350c6a10f5618ca387c69f0e1d1a5e3a986970f5a18ca4d4c6350f5a269e3df87070441269634e87588f031e043d1875693471d644d0c7770e19267e39f899d8f7e1d4a4cdc2930c8126664b6870a932f25fc3d54995801e003428e899392f218d24c8c7af131f1ec43cf498d89c211624c5c7430f461eca377c7a90ddd1d1634e874493131ecc31b43e586ea11041f28538930f1af439cc7a90e71261631a897792ee1c1a4c1c3810ac611a42a7862508a92606128816904421c1629e870512ff1f1c3c2497d869a1472159c6290566127a4bdc9130c8a245a4bcc77d12ef1efc3d64975813e02744a749738f461e2a4b8c073084525be18d84eb0cd525b634d878092d7026c11c4969869a10824b2c9650eb9259e288862a92cb1a843a8495d8006052c4ae49639232190c48b46bb8d761abe01f868f8d1e1aba4b0c5dd0a751a26344800292bf000c4aec03f0d121ee4356495b8c6a08dc3d589598f8e1c424aac04f080a255435c49578eba1a843d5862e92ab1ee43a5482990521fc400249538d420dbc4a8c7850a71253e0b6816f129b000c027868d0f761aea4a5c6bb009d252634c87c0928f022421b494584b618ca4a1c267114d250612a825b1125) (ReplayFast.packedGroup 6 0xfd41b04b5f867a10c24bbc07f0d1625dc10f49f784ca27da1ccc39906bd296e0a48a5a96bb0194031861496b70d241c74a45825e119c5224b5980420074222474f807e1d3a58ac46f097e105c58a4b578aba19025aac26f024a0cba5a9c1630a752d461e6835e969f2cbc21c4b4d86de0e3a5a5c69f0ef12d26201836f08821cf639e838e968f10041e38610968b0da42204b438246039c27d4b41882a1174218480b8902202a59fc40310f92cf629785330ade0d724a4c949043d2cee0328ad08e7b1d7439e4b398b821aba582c26516090fa61f4820a966f11d458a4b319662127259ac5c70a592b662598081084503ee27d84f901f6049c2008ad8966700b41c94b318222128a372c1270d661b92597c0eb0119256e0b4895a965b0fec1b68394965717043e74b2987861aea166c2cd164f04941954b2586920e5a591c415086d2c8608184cd129526164c2821e963f1c2c3a1838e963b01bc2214b1b8a1e14ca58cc3fb09f92c5e05480d0962b0d642184b1381fa13ea588c07908452c2e35c8b0b12952c3e1a786ba961b0d345354b0b8d5a0d0c3464b09810201e435686b10d121a9c0b18b0780120632582c2cb0db12c0e3ac8422960307640ee818a95ff18cc3d6899d0d721af44a586ad15da0d0c3488afd80f227e21a1c34308412bee1a6851e8db301fc56286d9043d2be608f832a95ef020410f4af5805a0e5a579c50d0aaa14ba578c14913552bbe2f7854a95db12cc25786ae95cf12bc5734a538efa270c28e8a5304412bae0b3816312992ba635c873095cf0ffc27c41558a6214b40e7815495cb07fc1944ae3925e100c4774ae18c4e091256fc3c90d592b76032806109f92b6e007800380061cda56cc6930dc92b5e257834f08412b5656a827104ce21d256ac87b04d6224a569cad304be09ac4484ad390ea095443b48138596204a568c40107fa1aea1cec39d0742188a567c6450ed52b3604d844684eb2b3443b827510c52b36130825f10bd2b2e08880de958709d401681908ba31744026835b0a652ac6560859c838b016c1f785a5038a06aa463c6490c8a231a557c029004a115254dc3f3070d2a4654889350b622492548c5191249210e2d88518907f1464397481f903e24bc2d8891e907700545484839880600b41ca43f787ee181c02b84ec906b0054009822c9063015402884ec905b186430e859c904f04540574825822a02c2033c157046100e603380389043208443b825910bd2086137825710c5207e2d585b71239206e21b80f5086112ae37f84ab1051206601480270aa5205e116822b039a055a409c2631023052410e480b8ade19020e2c59d038a1692402c12504de0cc23f7c1c102a91f4e38883288f9f051c28d40058ffe00123dfc7ed10151eee3f387be8f531f843dd4797900a1ea23c8c8010f2d1dde40487908ed71fec3bb47698fd21daa3b2c7dd0ed11d263eb87648e771fdc3a4472f8fea1cea396c7d90e5d1c7e3f1872c8dff1fbc38f405d8fa601720adc7d10dfd008e008802280331f3400c403b802a056a01cc011007500de00880368067004401c400980be0022017c05f005d006e02f80328013006c004402f803600ba019c01b006501763e7805c800b20e4002480b904a00123dfc81f00091eee40c80048f5320fc0024797907600123c8c84300091dde41a80048ed720840024769902e00123b2c81100091d2641880048e7720b4002472f90260012396c81b00091c7e41380048dff202c002405380a60012028c051000900a60148004804f009c00240238046001200cc0190009015602a8004804b0094002403f8e3e00fa001c71f00051bae38f86ea8d571c7c355404f8ed6013a359c7970d651a4e3cb86928dd31e5c39d46a98f2e1aa2348c7a90d211b2e3d486ca8d4f1ea435346e78f761e4236dc7bb0ed11b263dd87488d8b1eec37446c18f761b2209bc7bf026d01c639680708d7f1cb436d433b8eee0cea35bc7770ec90cee397833a83c31bfc0f041378dce04da038c6c500e1013e360804e8d671afc027403f8d6e00fa358c6b1007d1a4e359803e80071a4c00146918d22000a50ec5df156125d600e8974929f007c4a749ed80522a6a4f5c50f158526a61328a1c880b17744eb437b84aa26a2051c01d0145080e0318202824f0184093412980c204a2042c00b010908060318200829b00340a640a1803a02820b9c01f02e505c600f817086ef00841bb437980420dea1a9c02106f1003e007835286a3003c1a8403180ca1012004c009006100be004802e88130194204440780ca101a019c0090065020e0058082851f0a3c361441385162aba208c01713d90e2600b89ea870f00a41c4438580520e121b0c029070d083e00b83608077008c01d406d80da1042105c06d08250236009808c811f004c047409180260242035c06b041504c6035820e80d301a40984037804600da01cc023007102b601280ac815f009405740b1804a02c21aec01706b90836035820c826701a4099417f804e05fa0bec02702f90d8e00b836286bf005c1af4365802e0d920abc01502ad056600a815882ab00540aa43bb879a0eea178c01705e12b262b88640958f143c2e6852e958b0494132832a8f630edc24e47098f621c223d7c7b10f5e18ca561c5cd0b3a0f342964ac18b92172c02646b98d72013a55fc1df03ba)) (q (ReplayFast.packedGroup 6 0x2f4c324871f042608543b287e104aa2f2c3d687ab0f6a1ef43ae87750b221fc45e7865d0c86191c16e82db05aa202437f87bb06162f7433584c909c21fb451b80fb08852f763cb85910fe2190c40482990f222ecc00286490e3e084c3b282150fc209545e587ad0f7a2f3c322876b17a6197416d82dd0f5625643d987a10f9a001c2ed86010bfe184c308805d03ae03e459d459185321e443cb86490e3e084c3b282150fc209545e587ad13861ef43be8bd30c52189c00b801517ba1fac32186470c8a202437f876b09ae19dc3f382d5043e197420f84a70a32127c24e87f5057214cc2c8866a97cb07cc1fc861697c719dc4044be18c0a01725efc40309fd2f763148017002610e45edc4bf17b31bfc5ebc6470f2d2f5603c821e97a72ecc00286271747005c00a8ba297671e5c5d286290f2e2ecc3d687bd17a61924333871f0c8e191418d82b906321bfc3b584a5076e01725d9c2990f2219d43f38bb30fc2096c5e54bd38ce61fc43cb8bcf0cea1f9c31386490e3e191c32282130dfe1dac3b285f105aa19ac32e84e709ca169c02e8bd18352167a5e7c629179b129c2588a8d10452ece5d9879697970a645e4c6330f212f1e273805c972f004400a8b96978b0e043fb4bbd829228ba5d7c4dd00b92eae0498ba78236032a5cbc20903492c5e2e3853294eb110c3f64a2b824a0cac39289bd145517de2fc85f700b90a6614c87dd042626963f189818c921e5a382cb9b101101ae2a681e300d519ee404854b8c861e5a14cc2990f2d119602080130022035406880a70265109e0218011002a06840d281e304190a6614c8705084e1da42b7857b0aea1fd439680050c8616dc404899905aa2efa213c4650e0a0a642a58b970fd6010400980110cf61fd431d8bbd0fe212c4213807f0fae03540688107174e04ca33dc67b10772ef43f8467b853215a400285570e76189c00a80450a962e5c59e85a7080619ec5d786110f76177c408467b8a962e5c3f584b10c4e00540228b3d0b4e1e743de865d05aa19ea408c6711011109e1a684270eae1d6c4b6870f044205243ec857714ea0012382c465049a152c38287d70e1a1f84127867a8e1b004c0088b168e0b099433dcba70f75119631c82998a960a64126864108da1d24129867a8533189c41d87f50a962e5c3f580170022119423483ab0c820d9c1c0873b053201fc3eb829d05360a2439687e70fc2052416a81690e0a087214cc2990e5a05244c0867b97661ea214cc54b172e1fac314829d05320a1c3f382d5043e1c243e08bab094e12b425886ff0fe2135424f8b7113811196313883b0fea152c5cb87eb0fd20d3433d870b0e1a25b44d28811178a1f645e3864108ca109c25887f0978f152c5cb87eb0c520a741438427094e12b425886ff0fe2135424f846516e2114a5e2c62710761fd42a58b970fd6280c3f448118fd2189c41d87f50a962e5c3f5807f0fae11b4320829b053a1f9c39682d5148d19ee313883b0fea152c5cb87eb0cf601fc3eb846d0c820a6c14e87e70e5a0b54408467b8c4e20ec3fa854b172e1fac1a68011002a087c11082d502921eec3ec867b053206943f881f3041212c400284270b6e1d5c3d08a28978719e43ff4bc1977a1e5a2a5c7970a962ef63378ba48a97152c3cb4b9f81aa0344083813287d3005c008804507560fa41d74753824a28043a984fa94bb0d340a487808a972e7c25387f10fda18a40208045098e2a3c23a84790fd21d2452e87f50a96133c5de8808977f19c43dd4bbd8c921c7c3368213000a1d942db84030ce21f9c0928bbb85aa13fc540ca570cb9152e3f68b9f008201142628629098e2a3c23a86390fd2004400a854b0e760dbc32489fb0e3e1d8c10a89730fc214f40ae81690fb218f40d0454b974a18a431380411776152c1c2805909ca0fb43358a8109492eee2fd8bb98c8a1fea52ec627002e005452e4b9f8f2e2ecc5cf4bb78b6e00125dac64f10112ece10a8bb18c921f8a5d7c627002e00542988baf0ad21ffa5d7c627002e011400a8b3d0a6215bc2d385710fd228a45d6c1ff0e592e7e3cb8629151a1fac3f884b117521f9c5d587c10eaa010400980110c92191c38f86ff04262e745cf876514022e843eb4bab8c4e005c00a86490e3e084c3b282d50c86197440485a70cda14cc00285b70fe92ea63cb8ba78ce22e9632188089747169c2db85330fe92e86065863d01992e7e31488250162043424f4b9d8c5204cc082810b093d2e6e32787e287df0fbc2514b998026004409580a501952e5e314845f151d042e0858132972b17045c9c2d70cb92e460a5851a971f173c2e6804c971b0b24117469b8d36111250bc16901360dbc0168a170ec61d9c37c86bf0e2e063c05f832704792e2e2ba83ae929b0dcc1ba894c971313345664b878582070c1634a1d94a226640b4877b05aa25fc4ac853b047608dc07f8a1c932318444c88630970b05442974b8383fe18525bcc14916f12d7e3128b5f0a312e0651a8b7f8efa1e725bec2d902420cc25bdc23916da0bf435c4b798efe146a5bbc317057d25760a1895c95df14445774b758f0a184a361c28d0d852dce27486030cd52dc608680ac96df0f84081894a96db08e40ed823a96d70da42224b6982f20a1c0d04b6780ea087a5b2c573006a0eaa5b1c12f01a92d861358af08877004c00b843a87eb) (q (ReplayFast.packedGroup 6 0x37c25587d70fc2093c009801108ca0334049812d0f2208e438b87b7128904b608c87e705aa12ac3eb87e1049e0a7439682390e2a19b43928ae50009037e0218041042e046417a854b1012037c3df84d909561f5c09684670dc51bbe3018be088cf04643f387e101f6010c17b82f90e3e0afc5b7866a825b119c0098011025a029c06646e381be1efc2a5880902321f9c3cb84ab0fae119c3f0824f0c8e1bfc4e0809304721c5c3db81190fce1f844a2866f10011376377817281bf2f0406f436d81f6010426d84dd09ae2b2c02e86ff0ca219543b5871f027706a418c82c681bf290c3f587e109de12ac3eb81190fce093c3c880df08fa1fa431a87ad0f561edc4e189590d3e0f04284836d05f6075c19781290dc21b8c353813a8a13093c508436d82321f9c3f0824f0f2212ac3eb80df08fa18d43d5875d0f661d0c3f482170fa21f34009801115ee1a944a5836d088211141ee8093072a00bc0c082a10a12032a57bc1190fce1f841278a430fd61e4425587d701be11f431a87ad13860f043d5875d0f661d0c3f487d10f9a001c09d86a30d4e1ae41b68441088a0f7404e838f06920cfc358868d05a204fc10e43c185a62bda09dc6350f5a26745fe813a86d319cc3ff413b8c6a1eb43d989c30e86087c10e80790fa21f3400383690d1a04ec09f802f16490da63e88007067e0da4210838f07260f045fb802e937718cc4dd832a98070db42204b258d5e2ecc59240df94861e443f0843d09561f5c08c87e7049e004c00880df0836300c40482ff0c661eac3db89590d3e08e404980cd02362ff41954c03842e04643f387e101f6010c02084d718060bdc17c866b0e3e0bd416082bf01b62dba601c4ab0fae04643f387e1049e085c021804100260044319879705ea1eac3db82d512b21a7c1958b2917e7046c06640df81be1e42504c24f05f228225b7c1eb00ba17fc0d640df82321f9c3f0824f0c661edc34f87ab12b212ac3eb82170086010400980110f2e0bd416a8b2901be0332594c7e1087a04643f3824f01f6024c058810d0472044c17c87b185821c7a06fc4ab0fae04643f387e1049e03ec0218041023604b419582f705f20bfc38f880905820afc06f84d70cd607ac28281ad0f620172521c4ab0fae11cc3cb843b097e2fd236cc5650c8112ae3f084ab0fe2290c25381190fce093c36c87910f2e2f5c41184330fda026c16a87d10f9a001c34587ad0f56270c4ac875d16ce087411c8b6d047604d421d8445146e11bc5b787e916d61a32219c0170026116c20a8432948704643f387e1049e1b643c88b2914861faa5ebc2d512ed2ca625587f1002e004c5eb86ff082e12fc21c44ab8f2e1b643c887e102321f9c34587b70d3e1ed43ba87ad13861ef409284ef049e085c07d87d10f9a010c020800705aa01ec17a821d158a285417b82f905f60bf438f82bf05822ca425a84ab0d5e036c4a58bf3159d2ca609287d10f9a001c51e865d09fe0f7459446d98fc204643f3824f17821fc43cb86d918120bfc4118c031011302616a807f09622c0a601c7e102321f9c36c82fd05f61e5c16a8bc10fe2049412784c5180211d43f687e918061dc41998c0789fe100c602c66d0ffd0cce3f8833309552c662668b189807026c3e887cd000e1c2438a876116ce087411d8b6b026a1a34590894b06da2b3236cc1190fce1e5c16a8bc10fe204943f0824f0db20cac411872518021c544b587ec9803117c2c8475980fe1d645004bff85fe19bc4044bfd85aa1e5a5fdc5b70cb9131602080170026011421b843b082e131214dc47f05352fe62bb8b9697ef05143574119823219ea5f9c3d916252fb614b833497cf005c008840f08c60eba5e6c017002a15b429a4b63882e10e238dc6930e352a3e2ad89e8904b26742124591882a2a3a14dc29b066b004c0088b62866712c45e684171045046608c86670f2e2fd408c87970fc219c43c88bed0cee1fc433a80050c62192438f8be70f561d7426480fb0026004427084990fda20941608a37066a0ccc2c84be78c621eb43de80fb179a19143b589d50fea16dc323865d0dfe0b2427384e5057e2c4e0d4805c86231c5c11d411982320c4433546a189a22c4a2ccc2bf0b3e0b242d3865c86230c2c4d2411982320c42275c95904750c4609587dc85bf1a4c38d82de825703ec0098015045a0ccc117411997ce0c4408c87bf09d61e5c5dc8bf501f61064324871f01b604ac25241198fc204645f3430581b61284095c599058d0466338879104aa1a84338879117e61f5c09582550622197c33b86630fe21e5c31987ab0eba0c1422180930232192438f80db17eb191c37f43058256095407c83210996133437f83050126046406d8bb0860b1f443e68b6d060a08e25f9c6710f22095407c865f06421f443e6809b16da08e433b86330fe21e5c3d5875d146e1334182c6b30e3a19241824bf186de1fa25f7c09b0e912f9e5f3860117b926d60b4825f13692fb607d824d04aa2fae41a87dc97d319c44004be780ba17fc5eec7fb17a719143cb4bcf88c202b2568c7d10f9a001c091811f15a12f2e17b84c90cd529d604980a914e92ece1df83c1084103a6074832b01c6038421140e981d2039421143278f6a1dd43d987a10c2a0c9c27f42b1856206aa2c8c0cb0fad0a660fc8abf0c2503ee5d9800505321e443e880070f2e) (ReplayFast.packedGroup 6 0x1d243d6809b016a04944ce87bf0b221fac3cb87f10f7e01c44e086fe80e312b4211406f80021f7408c87e701f6004c00a822d045e0a4c164872d065207fc5e140018cf601bc06f84ab0fae085c08c80130022260438f800100e2035c18d80a2825b07fc082c4030c29035e08c821701be260438f800100e212ac3eb801300222e8406b89810e3e046410b810d09b1035e08c821701be260438f800100e201bc25587d700260044051c0b1174101c607d8043008204cc08481048003260438f87e101be12ac3eb81190fce093c10b80fb0086010400980110f2218cc3d587b712b21a7c000807105ee028c1c880cc814704643f387910fc201bc3f6824f0c661eac4ac82170086010417a8b2880e31f8406f84ab0fae04643f3824f0082004c0088239012604b4066403d81262fca000c7e100de1fb406f87f10f2204643f3824f0c661ed43ba87ab0eba256425587d7042e00043f5803d03020a84051807105f6059411b407182321f9c3f0824f00de1fb406f87f10c661eb44e18a8707821eac4ac85090f6a1dd44ce89810e3e1f443e6800712962bfc57686af02c22ecc11b823b00e213e2051c0130022133454c8bab088500f63f0879102321f9c12786330f6e1a7c3d58959007a0bec0eb8bfd065100f63ec81190fce1f84127806f0fda037c3f887910c661eb44e180010fd60f043d589590a121edc34f803d047208dc04e80a301ae04d45fe821c81af18cc3d5875d0fa21f340038aff099a11044a68371143605ca051c2d1043a06d4194403d80de037c0008483071604643f387e1049e1fb43f887910c661fac3d589590a121ed43ba875d13021c7c3e887cd000e00f404e823500e211041b380a30e7625341ba894b0dce1fc43c887e70c661eb44e187bd133a1e5c34382d509621914304821d0cba10840a1813f078e170a051c7f1002e00442b383a907f213e4042c4b10f2d01c617b86330f6625cc07d80430992132c21f86ff0a7a1fdc33586ef0c0a17ec06d81ad058d00f608c87e70fc2093c03787ed01be1fc431987ad13860f043d589590a121edc34f875d133a1f443e680070476110c22284cb1642133436e86bd01ae1ce401e807108420ce44a7835280e31f4400384f315da0b4450a821c807b01e403840018fc204643f3806f0fda037c3f88791049e18cc3d589590a121d7425587d70fa21f3423b87e901460bec232803d0002027411d8443088a13341b784dd0d7900f631987b70d3e1ed43ba87ab0eba1eb44e187d10f9a00f45908c03129500f620e87d10f9a1b040428b19154600f2042c123064a021410f403d8d82107401e808517fa087a01ec03d05a6087c19880e717be080a232c2170232060415089810e3e028c17b80df09561f5c07d80430082004c00884650126032c1c8c133020b04141c8446581460bdc3f0806f0fda037c3c881190fce093c31987ab0eba256411d81690fee110c264866b0bea1a1a051c7e101be1fc43c881190fce093c31987b70d3e1eac4ac84ab0fae085c0208013002208e404980a70146060415080cb025b046c0998109020a1192053c2d3024626ea051c1190fce10745fe806f0fda1f8408c87e7049e037c3f886330f56256411c809d0a121edc34f87b30e861eb44e184ab0fa21f3410f832903ae021436386cd0d721aa40178b2c80df12ac3eb81190fce1f84127865108da1e4431987b70d3e028c3f182f90596193c5048809023601ba051c7e109561f5c328846d02321f9c06f87f1025a0de43f58057042e010c0208467021e044408280db0dfe12a405182ff101219ac17a80fb00860afc0d685f10d0d028e25587d70ca211b43c8811901be04b405383790fd61f843f3824f0fe22bf410b80130022032c15081810c661eb44e183c10f6e1a7c3da87750f5625643d98743133a11ac3f480f9087a08e4051823688cf04643f387e1049e12ac3eb80df025a029c1bc87eb0ca211b43c887f10c661eb44e183c10f6e1a7c3da87750f5625643d98743133a11ac3f480f9087a085c00980110caa0bdc08b831b021208e411b880901960a8432681810dfe106424f84a715fa028e23382d10145195610b811909b1194609684ab0fae029c0088013019a042408c8105042e269426cc0fb008601041c8446582321f9c3f0824f01f60cac50482c90f610ffe2308b22825b1e5c0968ba487230bd4160412d825a138437f84e900ba010456580fb0caa1c7c09d86510ff50de6230859081471f443e6800701461b3c3688aed0d5e1aa437483ff15ce0d241a1802f0d1a0e440b683e106f101be21e80df0fe212ac3eb87e102321f9c12787d10026004400384650472024c066846d08c21e443f586330f5a1edc4e1869f043a087c195832908ce06d4037811f15da1b3c05144658fce1c5438b87250f6e0ca45e487e708da19b42328005053a2eb2233c0df0fe204643f387e1049e0cac08f8329087a12ac3eb82170026004404980cd019611b4235846105421e443f487eb030218cc57e87ad0f56028c4e189590d9e087411b86c5036a04d4586814c825b046406f8041026610f43f884ab0fae1f843f3824f042e1f4402180070f2e0bd416a8467025a11b423584610f221fa43f5894509621eb43d587b715fa26743de89c312b21a7c32e821d078208e419581bd023e108405183490d5e1b3a096c1190fce)))) (q (q (ReplayFast.packedGroup 6 0x2f72037c06f0e760c143f081730f22028c4ad406f80021fd405a87ff002e00542aa89e8800305cc3c880b50ffe0c143f080a300021f7408c87e70022005431987ab0f6e256434f837106520cac0f980b90ed211943f6806f0af204a40d2815d0522037a037c1190fce028c18281730f2201bc31987b70d3e0dc419580b90ed211943f687ab12b20254194837903721ed43ba875d0f5a26743e887cd000e1cb40da81f50fd6102423387d708fa1fc408f81610d7a1ac426683c3079213e20b0c1730f221f8405186330f5a26743d589590eba04643f383050f6e1a7c1b8832b06f20ca40dc80b90ed2025423287ed0e5a07d40da87eb0812119c3d986f900021f3400386a70d96002404184250a2e0d1c0c681610d21119e18287e1014604643f387d10f9a001c04d811d146e08f422283e102c21ae456f8b0a88cb01bc08c87e708d6118c3a481250fe1025618287e100de028c11c8095013a1f5c23587be881305cc3c880a30c661edc34f87ad133a0c1408c80e90fcd0de605c8769014604643f3830502e61e4431987b70d3e0dc419481f30f5a1df405a87ff06f205740948aa10e5906d60b9806f00021f7408c80fb0026005423b8a548253004400a8579033d02e605181730f2218cc3d6877d017206d45128128836b05cc3c883710172028c08c87e7060a18cc3db869f06521eb43be81b50a3504a605181190fce0c140b987910c661edc34f8371065202e41bc81d506561ecc3a187ad0efa02d43e8800708ca038c35787030252080c3f5818315f502e60b9879101460c143f086330f56256411b87d101720f2400380a302321f9c18281730f2218cc3db869f06e20ca40dc832b01c61abc3a687030f661d0c05a81d50252080c3f58187069a0e5c1c984f706970f6c20440b9814604643f383050fc205cc3c886330f6e1a7c1b8832903720cac3d589590f661d0c00087dd01f6004c00a837908ca0d2c1e18397030e1f6411682910e9202e411c446582e61e441b8837902321f9c05183050c661edc34f832b06521ecc3a184650252208a1bcc7e102e61e4405186330f562564182823682531f4400383790d5e1c0c07d8013002a00043ee822d016a05cc03781190fce07541018181054a11cc094811f0fe10de603781190fce048c09087f108e61f5a094c0fb0026005400087dd045a02d40b981190fa21f3400386ad0d5e1ae43708703040606040c382a501660de40948b2d0fd911960b98791014618cc3d68391933a25a21b8c00106a71f7407d8013002a2e3205ac3530fe205cc3c881190fce0c143f0806f014600043ee80fb002e004c00a822d045e18dc16487ad0f661eac3db877d0e86256434f823906520cac0ff87d905221d2404d80b90f7e116c23187eb0fd202d43fb89a10fea0d344ff860f072d02d603780a302e61e4408c87e70c6e1eb44ce83530fe21f8400087dd060a1eac4ac823901f6004c00a822d045e0b243db869f065207fc3ec82910e92026c3df845b0fd60cac05a84630fd2025409081fd046e05b40b9879101461f443e6800713f210941e2833f12bd0d4e0b9879102321f9c18287e1014600043ee8013002200544a287ab0f6e256434f835305920ca419581f303fe046c09287d90fae0a44065819d0126057411e435380021f7407d8013002a08ba182c0010fba03ec0098015171a0c12192c017002a2c5a182c797159e0c143ff81190fce1f8417f8809002e005433983250fea171c58d43258fc204643f382f90e3e0bfc40480010fba05cc3c88797128a1eb43de82f701f6004c00a822f066604ea182c1730f2204643f387e105f21c7c3cb89450f5a1ef417f880905ee04fc25386450c8e1dac37f833306da075e33580fb0bfe1804182805c827f19745fd8645027d05ce03780010fba03ec00980150c7a08b206fc749013608f2037c0010fba04643f387e101f6005c009801500de0bdc17c82ff0e3e202406f822f05921e5c19981730cba04ec32285a70fea2c6c3b5417381be00043ee87e102321f9c03780fb0026005411787f1059208b417f880901461f043e289bd0d3e18cc4008293052a1cb43a4880503fe301209dc2c901f619745fd86450c8e169c3ff876b0dfe17c433584e709ca017409d81a90936168206fc1190fce1f8403782ff101219cc3cb800501be05962d585b7027f2e8c3b5850f0fe9037e06f8791014618cc3d687bd0f6625cc00087dd01f6004c00a822f05921e843f081190fce0bfc40482fd05f60bdc3e887cd000e19741b68645094e19ac3b5843b0bb617ec3f589910c261cec25d84b903fa14e435783db1295037e3f0811917fe1f9a037c0a300dd035e26d8bae814700043ee80fb049a20d2037c0010fba04643f380fb0026005403787150e2e1c943db8633100208b41178293052a0b24396874906560ca40ff81250ffe19e43f840718fa21f34003853d0a760f8c4a586af069e14641e4842080df01bc39289bd179201bc3f0823702ba08e404980010fba04643f380fb002600541168293052a1cb43a4816901361fdc3df89830fd201c44e08bd880e31fc409287970fe21ca43ba833309fe190c2018c05101101be00087dd02321f9c07d8013002a01c4400806f045a08bc3f8829505922c9c3a440718fc208e404980010fba04643f380fb0026004400a822f05920cac08d80cd0c6e) (q (ReplayFast.packedGroup 6 0x15945b441d58c5e093407d8013002a0c940ea87f103da1f5c1268001059e07140008b9901f61e5c32286470c92190c3b586ff0e3e202415f840983b62c4a1bcc00101f60912167c797059201bc3fa84b10cba190c2db88090cea1ffa0f6c24d01f6004c00a827304da07943dd41d58f561d74316841d049a03ec009801503da1ffc1bc873b059e07543dd42cf849a03ec0098015059d0ee6000801300220bdc1208ba706590de612680010022005433e87e704e21f642b08179034107b63ae824d000203ec00980150c1207b43fb837907722a7c396826b03c90ee630483790707071400040df800203ec123855301260d9c1c180de86f3093400080fb0086004400a87e704e21f641b8c179153e075c0ce41ed849a03ec009801503da0c963f382cf84ce07be11687dc83db18b420e824d01f6004c00a81d583aa1d2413681e58fba089c3cb82e5176107560008011148a0cd423e81d483b717fc272866a83af079410641c5861e0c2438241b58c3219aa0cac3170cd505ce18e831f00b9035e0f6817c8173049403f80ba80df19ec0378801180a02e403788010c121e5c00b801501ae14cc2878bb881fb07bc0be40d782e6155c06b800101f6010c02285210bb218ac07e863b048503f6022817d00b607bc0f3866b01fa16920b9c043002e011400a85350a62143c2ec40d780020a1c2b880c78ce2109a05cc7970147000418b8bb080eb1ef4391406f818e0bdc05c80750fee005400b89e90aaa0014037872d0146000431b87b70d3e152c404830f15ca1f9a063c0d7002e005403a87f70a1a14cc4f485550086011406385d90a9604ae2fd880881af01d43fb850d01f618aa063c017002a01d43fb850d0a6627a42ac85550086011406380d7035617642a585a5101219ac0e280fd892e0ee207cc00101f6154c1258367089e024c06fc4450fd9035e00080fb00b605ec2a9824b089e0e12063c017002a01d43fb850d0a6627a42aa8043008a176406380fb058e02e400b801500ea1fdc28685330b4e27a42ac87e90aaa00140d487970a96202433584c901ae1fc41998a811491031e03a87f70a1a03ec31580df0cd619ea05cc0750fee005400b89e90aaa143429980010c5a03ec00982c9045e1d9405c876b0f2e0b5416787bb0e3e0c244ea82bf0582164c06f866b018e19fa06fc04109322b2a063c01501f6004c164822f0eca1e5c16a87bb0cee19ea05cc043008a16242ec407580de1cb4051862d000203ec00b80130022005429b80750fce037c00281ff0c621ecc3db87a112e61a7c05c85a70a6614d428785850ff60e2c2ee85ad0b5e185429c853b07f20f6c1b3815d02ce0e9c07c82c9045e1d9409582430496031c15340f98fa21f34198832915a203f44aa40b980de1cb405186310f6e1a7c3d987a100ea1f9c06f800503fe000411987d10f9a02e430983310652177c2f085e301fa1acc38e87970c920c1a05cc0750fce03ec00980150171037e07c80de82cb05f41254129842e1edc34f87ad13861f9c396862d000205740b282f70251059600080fb0486092c05482a682571edc34f87ad1386000417b864b101204a618b87e30596289c502407581f201d43ff80df864a2f7203ac06f0e5a028c09587650c621ecc4b9800101f6152c404830f0252037c29c853b07f20574121824b050201d407cc50f17b901d63a4809300de1cb40b38367014618c43d9897316a61ed439087a10c1214dc31680fb0fa21f3400b8011000e005429985310c56169c2c28613074e061c22480bd0fda02bc03a80f8825300042a58809061e01bc39680a30c621eb43de80fb0bb617740ca866b0ed6143c3cb86490666191c38f85990dfe06a42728bc681f303e44a640df80de1cb405181651321028e07d824d04d62faa037c001002e0054051873b00de1eec13f81d7000a18bc3d987a112e604a42b987e901be06d43f6836f080a1dac28785330b4e000413f8011002a05cc53f819c836b1e8409485730fd2028c39d80fb0b22105422d87f10806076c31540df800201bc3dd827f03ae0014051873b0c5e1ecc3d081290ae61eac3ae862d01f61fac06f81d5036a02a4182c24513920c3c38241b5800218b4051873b00de1eec13f81d7000a18bc3d987a1025215cc3f580df12e606d424541d58fd2004c00887ed090e120c1b7812f0233298422240df81461cec03787bb03ae001431787ab0eba1ecc3d0800104fe004c00880df0fae1c3406887ed012604645f8844481bf01bc3dd81d7000a037c3b2868b0f5a2674500879703aa0cca0edc9730f42004400a850f0ff61774555861483af000413f856d172d075603787bb01be1d94051873b0d161ecc4b987a1000209fc09481b5832a06d40b2c1650f2d06d6000827f002200540b98a07033906562ef8be282e7000407d81f3032a184c4f785df02c30c3c404412981461cec00b8011002a14d429881a50b4e143c0f987fb0bba184a08cc017002200542b98535034a0ebc2d38be480df037c3b2826700dd037e00080fb0026005413c822c80df03ec009801500de02e6164822f17fa1d9204ac1db012902d609a821c812b0754194406f812a001403787968147005c00a8a8e80df18cc3d687bd000204fc32186490c8e0ccc253864510121c7c37f876b06da0c5c0eb4001816a1ffc00087f500de1f6404acbcd0b8e) (ReplayFast.packedGroup 6 0x1edc3be869f03ae1f640d08179034a1cec0f9897d104a01fc10d87d7077212a2052c13b002a03ec00982270eca00bc09f879101461fac0ea8001002218cc3d687ab0efa1d7405287e903ae1f640d081790e760dbc1bc40a5814604fc3c881d50c661eac3ae802f000203ec0528367088a0de404987f7048a091c0bd837f062a0172052c43d0002005c009801107520eac207840b090a03143f880cb0126029453a85d700ba132440485f9062619aa1bcc1d5000203ec2228a95012627721b8c06f0fea0fe420787e9069a2d3205cc001012602a405c874886d7049405d413b8f2e04ec5d243438b621fea09dc797027e1e4403787f501461fac00083170ce60a6c3f887ad09621ef409d4337814a0172017c01501f6004c01781ee81bf195c535402f83aa04fc3c886370f661d0c37c87ad138626743be806f0fea028c3f587e70f9a001c06f87ff066e1f642bc85610fd21cec1a6851912fa06f40a1882500f201fc040836b07860f241a183970d121a8c017436b8fa21f3400386af0d5a1a94344802f06d60e4a19bc06f0fea05240eb87690abe1cec28e834f059f0d1c03787f502921f443e6800704422a1c03f8b0883af01bc50187f481bf075409f87910c6e1eac3ae87b30df21eb44e1877d00de1fd43f3800101f618240eb872d0afe05240ff8a5b1026062c3b5871f02ba14441218315062601742fe80de83af18240ea813f0f2218dc3d5875d0f6625cc05187eb00de000407d82cf0e7615f40eb837904860c7e000815d02ea14ec4e585db101219ac264811514ea0174274882683af1824167873b0f6e1a7c3d989730fce000402180130022005417b81d7033a057412089cb10120c5c3f182cb12ee0cac3eb811b15750b3e00080fb0086004400a8370827f1e5c41d83250eca01bc3fa80a30fd61f9c277854b10120b3c3eb813f09021fa41a6879705aa12c421087550f822fec60242cf864a1d9405187eb0fce0754604879683db000417b8317160a1f8a09fc041002600445cf40a38cf6028c0f68749064a1d943f3866f0f2e041e3f882d50666131423a87e9020e04fc6024107824a1f0c3ba8c0681470b3c0518bdb0865028e3c881070f2e0c7c0518ba4863f1e440ea86330c8a1dac3d98973000203ec3218809048a090c413815d0cd6176c2fd853b0e750b3e3c881070e920c943b287e70fe20494167879703aa000407d82d513760bdc12242cf8fe2041c3a483250eca1f9c0ea82cf05ee1e5c16a8ac50f5e1c92184c3170e3d0b3e0008325020e04643df80ab0f2e09a6021804105ea09a45fa429b83aa18da134c0fb0c8a1dac324871f057e06a402e81db1749046607d8043008210f40578113021a1e5c17a82c11761041e03787f5064a1d943f381d5000203ec009801102321fdc0838473018a032c3cb82d505362a7c134429b93ca1edc34f806f0fea07540008011002a0bdc120832903e60674134caf10e5908262658442818b000407d8041018a04cc0848244820f01040098011020d0466020801300220464083c0d501a210ec0838bdb0265046631787ab0eba0754009801108e611dc23087e90fda0dbc54a815d0232000402080c50266042412441d5849a075441182690f220c943b2820904ce1f9a104c1d5104609a43c8824d064a1d9413687d704d61f64008801506121cec31787b312e608240ce815d0a7a0a6c23b84610fd20dbc3f6429b83aa208c134879106121cec31787b312e60934192876504d61f64008801504da1f5c104819d02ba14f41b387b50eea0a6c3f88001002e004c06a870d0876046c3f684a706de13fc55287688413004c0088209066e0b3c06a4309849a075441182690f220c943b2826b0fb2000407d81c5153d0b3e03785370022005423b84610fd215f43f6836f14fe068214dc47317d909a612683250eca07b43a4826517521eea0f6c013002211e406a843b0a0a13120eac1d50f821d843c489bd0c5e200413482cf049a0a6c22488090fb2113c0f6857b0e7612a43f442cf800207142324269849a07543e089bd0c5e2004192876500021e2407d874904d209943ec87bb03da2fe4338873b000a0c2440441d5849a000407d81d510020c943b282cf0f0e0c7c40484670e9209a413287d90f7607b45fc873b000a0c264e5815d0486193c184871e88cf0c7c40482cf0f0e1d7c0ea880100020a6c23283091735119612683250eca0004020801300221f9c13187d908da12aa14dc24d064a1d9400080fb048a090c04980a902ba1fb42eb87f105361f9c13187d903da1cec23289cb0aee1ffa18fc24d03aa2004192876509321f9c13182650fb21f5c0f6873b063e113c254857b0ed10c7e00080410026004418f84ab0482032c23380d08957010c0088015033a06842bb81d68953000407d82450486024c054815d0fda0dbc34d449983aa2fa2167c1d51002152c40482cf177d03f637780fc859f0934192876504c61f6416780c688fb12c4210446d8482032c068810908cf11fc0994465802e00442eb84450fe20d9c1b7876908f60eaa227c24d018f19b40634449849a03ec000824501260c943b2826304d21eec3eb829b01521fc43f685d710210c9607d883482c3004400a81a102ba0004002842713960582167c06f0fea26743be824d01f615ec3f4834d12fa20d43b28219084907b60008011002a))) (q (ReplayFast.packedGroup 6 0x4f44a6416180de1fd43e887cd000e07ec0fa8189161e1472062c4c900020474269810310120cac33580c5061104ee09f80570fda1cb431787b312e61eac3ae83e50f6e1a7c3da87210df21eb44ce877d00b61f9c0ea816702c60114221813b023a040c05f8187065d04ee0b38163008a01bc3fa87d10f9a001c4a5894d0db601dc2118425027602ec1a78185024212f459c851a808b1f443e68007008904fe02b87ed00de1fd4396862f0f6625cc3d5875d07ca1eb43be87b503aa1f443e68007088a2a5429c8099012e059c575894b068e0cec3648519077a16341d840b980de005c00880b8827701bc3fa8425068e1f443e68007017a030404c809702422bac0c6818f028e07d403840a58e92015c3f6872d00b600bc0ea806f0fea1d94153807f00ba1cfc08a876908f6029208ac36f069a2cca052c1d500b61f9c39687650e9201fc02e879d0e7e00bc15380570fda01bc3fa8115000a07fc09d83f9014a185a09dc017002218ec1d74115802e00441b88b8a81fb12fc54640c78a3a075c054c3c7059d028e277833280af015c33d405d80de1fd40a489a680af2f6405180010e5a016c3f3853703aa03ec021831709c2015c33585db0bee03f4002824b01521d2406387f1027604541648b7703d601740ed81ac827701bc3fa87270f42029451a40c780b61f9c03787f50cde1e443cb862f0b6e1ecc3d08a348147016c3968bd9018e028c3ee41158e5a0494402832b03fe0bdc3ff80570bee19aa063c7e303aa01bc3fa805b0fce204c4e187ad0c6e20040628c010fd6291c3b48469005e1c2c4b98bb508320004270845108a60d9c11f8ab30a710316165835281730e9c1d5840f0afd028e07d80430082004c00a82f3045d015e00080fb00ae02ac0b2405b80de1fd4017800105061e4413b876503aa09fc3968bbd0a96202403787f50f2e19d45db40458132025c4a6402f805e000407d80a30a9620241878245048602e4338879105361eac3ae80c702ba000418781d5002e004402286750cee031439d817d152a016c1b38114818b0fa43f88001002e0044022817b018a19ac2a48603022b082c1d440c58126045422680c500b9031e01780010a96202418780b90ce21e4414d87ab0eba03ec1228093048601bc33a86770afe1fc40bd85470cd6045402e8b73018b13943f682090dfd02e62a58809014602e4400857b018d02e607d802f0002152c404830f153e1cec05180b9000a090c122829b0f661eac4b9875d063d02e62bc8b968147075403787f50fd202e43c886370f5a267405187eb069a108406280850fe1031605187eb00de1fd43f480b90f22075431b87ad0efa00bc3cb89ff0b6e19f43ff40a3814602e40178001018a07142c8800101f60914226867b000203ec09d8242818b00bc00080fb018a024c18240c5805e03140b087f100022e6405c87910fda075405186370f561d7407d854b10120c3c1218209027e1bfa0b0c473066904fe3c887e9027e000426484e5153a01740bd87f6827f0004187813b80de04fa062c0b9014601bc0178001018a04ec41382410f2e2e9409fc66b0cea151c2be413b805e000407d8304818b000407d8243048e0c3405740a38146200405ccba9005d028e3f4802f03aa000407d8011002a18dc3d9897301461f640d0817502f22e5c0ae873b000a272c54a816110120dbc29d82450f7e176c055805d09d219aa051c02f01f6004c00a81e50146075403787f50c6e1ecc37c87ad0efa00bc0a480b90a3601bc3fa81490b4e03143fd85b10f2d031603787f50fd20d34411800101f6031439d83830486057454a838d031903163f480010bde1444577854d02ba062c0c681f3005a27b43eb84610e1902e60378a3b0fe9028e03787f5000a028c052c5b70f2d028e03787f503aa18dc3d6877d064a29443b2402f81f6004c00a802f0fd203140f7402f8fce04fc3c8802f0146109c39681d50c6e1ecc3d087b70d3e1eac3ae800101f6029440480b90fda05cc1b3844506f2024c3fb824506fe04ea0b9c00503fe01bc3fa8017002201141d483ab07f2185c5c185a70b52176c3b581730a0e082a0b9c0010086016c1f583e70cd6168418b81aa817300140ff80170022011405c83a907560fe4231846b17061fc410587490bb62d541f582f70cd502e600080fb06ce0df41c0813b0e76090c0ae8a94814b1f9c09f8791005e028c00284270e5a075431b87b30f4225cc05c8367014a273c5e287be817307fc03787f5002e00441d483f90c2e2e0c2d485db0bbe1dac4ef87f6814b04fc3c880a3000a075431b87b312e61eac3ae800101f60d9c4e784450fee024c1bf8245062605ca051c0a50fc61f9c1928765059604fc3c8806f0fea028c3f581d5000203ec0628769017205cc14d824504861eb44e18813043e1f6403f8175066e1f5a0b9c7e30fce0c943b282cb005e04fc3c8806f0fea0754008801505ee18cc5b087b70fb21a7c0d281f3065104ee0b98000817300bc09f879103aa005c008840b07520d9c1be837f0fda1cec3198a3906f1029601780fb002e004c00880150276089c3b280a50f7e03143b48be70fe202e4189840b06fa0ea205cc13f0f22028c3f587e703aa000407d829b048a1ed439080b88627000418a831300b90316017813f0f22028c3f587e703aa01bc3fa8001002200541a686370f5a) (q (ReplayFast.packedGroup 6 0xe4a035c0850c8604aa02dc0110fee1444000802f002e1f7413c827700de1fd402185a70b6e1ffc2f7855f00d6016a038c797005e000400b87dd04ee1f9c0ea827d0f2209e439686370f5a1ef4322876b00221fdc0ff87ff0bde01c4042c0010cba190c32480a310121c7c3f8831706da19aa038c79700de1fd402c8517010a01c44114085805e000400b87dd04fa037c3c8407180221fdc322876b0a2203ec315841717e9016600887f70f2e00bc00080170fba09dc0ea827d0f2201bc3fa82790e5a18dc3d686450ed614443d5875d0f661be43be80fb0086010400980150a36169c2db87ff0bde01640f9805b0fd200b40c6815d045e0bcc315859f055a03e202dc1d5005e000400b87dd04fa1e4431b87b50eea09dc3f380110fee157c31183f9081e1fc409280a309fd0166561818b0ed205744f3405783aa00bc00080170fba09f43c8806f0fea09e439686370f5a1df40a387970b82146a022c2db1355005e00b80450f2d013e08680ae808b19143b580430082085c19082f5000203ec32186470c92202437f871f062e271c5bb81db01b62c4a00bc06f0fea000401781d50f760a0c13f87910e5a052431b87ad138608743dd879703aa00bc00082830f2201bc3fa827f0e5a18dc3d6877d0292196428d4011800200bc02282790eca016c3f382870f220a143a480110fd607545eb879680232f6402787f1000200bc02282870f2218bc3db869f04f21d94142874900b61f9c3cb82d5158a0bdc02b80590fda04640178001008a0a143a4805b0fce049414387910c5e1ed43ba87b312e6075407d80170022092c0ae8197152a14ec1b385db07520fe427e84c9099e19ac40440598fce1d943f887b70d3e1e5c16a8ac505ee105c000826908ba02ac271845280af016c3f38001005e011413c8765009e1fc41428749050e1e4431787b70d3e1e5c16a8ac505ee105c29b805704d2016405584e300bb0d8422c4057800200bc022804f050a0a1c24484c4809f00040178045050e1e4431787ab0eba1ecc4b987ad138609e43b282850e92060402d87e703aa08cc3e887cd000e2f6c219843b0fda11bc3f4836f152a14e40ee879705aa2d9c05a81710dda1bc43468b6b07ca27ec080804e808b01c40548001005e0214144874904fa1d9403880570fda01bc3fa872d00b61f9c0ea841d00fe106c02e80450daa1cfc3af876f0f0e1fc408a81250ed202ec083843f0992133c29c88090bb607b4335408580e2015c3f685370f2218bc3d5875d016e1fc40528749010a11044fd8367017102963c8862f0f661be43d6877d00e20294054c823082e2f62042c0b70fe21e4403880570fda016c3f38537005e03ec009801501660a9c11782c9010a047409080a906ce0dbc05cc769017211bc3f58045083502a603787f50e5a015c3f6862f0f6625cc3d5875d07ca1edc34f87ad0efa016c3f381d5000203ec3e887cd000e2a54222815d02ce024c04b894b04962bac17b832903f6060c35783450a39021607d8013002a00bc02d80b3054e08bc16487910c5e1edc34f87ab0eba015c3f687e703aa000419582f7010a2a54222815d0126092a042c7910c5e1edc34f81d501f6004c00a802f00b602cc153822f05921f9c1958103066202dc3f8872d00ae1fb43d989730f561d741f287b50e421be43d6877d0a6e0d9c1b7843f0ed202fc05c818708de14ec0b187ea80e3015c3f6872d00b61f9c03787f5002e004403887f1018e107405480850f2218bc3d687b30f561ed43be87430eba1dd40528749090a049408a876901fa110455384fc81fb01bc3fa872d00ae1fb406380850f2218bc3d9874301521eb43be80a50e9204543b4841d00e212143f88537002e0044265813f06ce0e9c1d5861f0afd021606380710fe2021407e4107805e005c008844109fa0d9c1fc83a70c7e0ea207ec0570fda000401782890e92031c13e876500fe075403887f100b61f9c092872d00ba1b5405d8097013201bc3fa87870ebe0f940a487d10f9a001c3a98781087e0d1c575853c818f01c402d87e71046031c3cb8001005e0a243a4827d0eca041c5d240c780e21fc405bc0570fda1cb402d87e7005e075403787f500021e4431787b50f6e1dd434f8797016e09ec3b28149018b0b544d540b78f221cb43f3802f03aa000411980fb0fa21f3400980150e920a9c09280a309fe08bc51e864907ba0b2426784d1100a0cac0fa89d9060d01c60388bd8815300bc0ea80010dea1be43d98637100209f414487650e9201fc02e40a580de1fd4396805b0fce00bc0ea8001051209ec3c887650c5e2ef40a487ad0a3a25f44e180a880e301bc3fa872d00b61f9c01781d5000203f43f58045051209ec3c887650c5e2ef40a487ad0f661df44e186f9018d011602b87ed00de1fd424684ef0e5a016c3f3802f03aa00043a480a504fa1e4431787ad0f661eac3be899d0df225cc3ae83e5027e04ec29d8071013205cc022813d031a062c05b8161084612ec3cb407180de1fd40ea805b0fce1cb40178001014a09f43c8862f0f661be4277848d0e9204ec0b280570fda25cc29d85db027e1eac3ae83e50f6e1a7c3da87210f5a26743be8443018a058c090807102e717ac2f18369101105960fd81470315058e02b87ed00de1fd4396805b0fce07543e887cd000e02ec05f807d00ee0584197818b03be) (ReplayFast.packedGroup 6 0x23e2233c51d1086227c0a4888888cb2b4c318446395aa18da230c2d51375113e0ba8922889b248c41e885b1256223445d80171145112649f890b099e245a223c9391212133c48a443f86de241a21ec92906de23c221dc6430c8a24d2219c91908fa2402213c4b114d51096498864b1279106e258890e882b08a41178291011d103e49f864b12650e061c0869f0f05102e32289308813191428c891c880f24c4322893a87ff093412a82470f510fbe324871e87db253c11b40b5809a0ed405a433582560cd2086c10d01610f8e06a8ac90071059e0b385e90a750dde2db89e2825305a43d989730a760f8c3d58959025208ec11b8abf06ee03fc4c34107882e041c1dd84a287d717ec33543e981120ffa1f3c50d0ab615321f0ca5b0b522e021eec02704950f5621b881b01190cae16a832a863b084413c8a9e838f1a8c00d41a3834606840e3820c84871914477417b82f60c7412143cb84aa18d21e0cbb316b50ef62f28a6e8773188430e81d2872f0e5c24f43af882e27c41cbc49d01b20ed4026438d871a219412d8862871b09cc13088a6815f009c0574383863a0cda1c0c1ff16a90ba617482e700990a1618b82330cd6092c142882686ff0aec1a240f3901a03ca09dc80d0275000640680008173203405c40b5901a02d2054c80d015100de406803680672034019404d901a01321bec027005215421bcc80d098613040264323901a139427387b885c320340a88b850a620f54079412b901a04aa0e8c1d1039e08c20b2c4f916860592110c645124d06de0568453082a023a00bc25102d2052428e877b0f0625fc4ac86fd0e1e14ec29e82370476005c0c5821d04420f8c07f81b70646039435c82e086e31cf4222436d8982128a1b5c2ff0cc10da63cb83538c861dda1a5c9370c8624e21a4c25b14cd0d160f481aa86871e3435b84cf13f50cde302866a866b036416242d787ca299a0fec2d703fa0ca2071c7b70d3e1eb43de82d901c61972199c645113d0cb6451864311490c9633688a0863f011c26342cd84b20be4166430d913a0c3448842dd89a20b7218ac3e70796082a189c07f04ca0daa188c90511a6242444082d50b6e098c4cc430f804e0094125430d90d6071446c401584360052051c5b701450c26129896a860f16d45c84115901a03ac026401580160452006c00d00290c1612b8a1685c700844a642dd803e2baa135c26b17790b6e03086e4859f098c54340438bf6010a165c21516ed0ac61f68360810b149404242ad8a221daa153c66d11e102ee05d86bf0eb50a6e144880a85071a5c2104281824a026c34e80ba84ff093c10e4277823e2862137c4150c5509a62018990818b099c0624241880617743cd8404847f1e7c53e4233842a0c5c12142278f6608264b98a2084070a4411641fb86221e3a0fbc5570c8107d638d82e283df027411d41ed883226320f2c6650b3d076e109862a83af1ae41ba8b8883ab00b4137812503fe100c27e87710ee61bdc3a087a103222bd428b8a28837f06e40df8330800f001c31741c584ca3022071c0e30655070e3478202837b12e41a4842081f307e407c41978b7a07f4309418d862e26da0c4c52d0a6606642c240998132134c2214187811e08ba0c2c1ff0661060e306832c82eb18bc0b9c9790a3905c616e89aa82cb1d3c203416388060d343088b7f0a31058625889f482bf07dc0af818e829702c40694147811210d209fc387075904f60a489f3102504a63d589590476027404d823701fe1ecc4b986f90a760dbc55f894d0d7204f43518b06822b19143de899d096210845888081022a197206bc24701ae0912079c22d045203cc094413b842608a4095c2eb05da0132094c1d10099048634a8798823b16fc512411993861ef44ce826705aa00bc58886451356037c1e08115837a00541e3803f0f2a170a083c41707de27c2081c24f046d03f609184b309f502be3148243048e044c05740fb8742104207cc1fd0d7501160a58044818f0ce4220400180022e3a05cc0010ba1014e0008052816f000441840b580022ac2028c00100a10096000802480ab000402a40278002009a014c001005102ce00088188157000455740a980022b02052c00115250136000804c8147094450e408587aa0d7a038c477019901be0e182b080d709cc515405b838206aa02cc2551355015e0ff8b550e91010e2888552805f0b5432e4015869e0d1c4ae4013802a004c00b802e808311141f084428027146c3e78012805f2bac4a5818b03721aba00bc167160214ea00ac147002704f44af4011813602ea003c9e10849000633d806f0fea000401780070fae09ec3b282850e5a052414087e705121e440ea86370f5a270c502871f0efa00443fb80fb0086010418b80130ffe17d4335879705ea2ddc4e38acb022200541a1851a802b000418b8408802701bc3fa8001005e001c3eb827b0eca0a14396814905021f9c144879103aa18dc3d689c3140a1c7c18b87ab0eba1ecc37c877d00221fdc07d81ff14b6062c3b5815d025214442fd855304961fb43358367012613242234007802e1f7407d8013002a2e343cb805703aa00bc00080170fba09f43c8806f0fea09e439686370f6e1a7c3d987430f5a1ef413b87e700221fdc3e880070c8a1dac02c807116fa201403585b70b7e145c02d86af0fd21d340168af50696))))) (q (q (q (ReplayFast.packedGroup 6 0x192c49888db116a0bfc4dd454b8ce6104a0c3c21305ca1b0c0c34413867a145a05ac5f1016904562a48043022a1614209854b0d0118b602a859d03d6181a2a5c549008604541ae8049079e0cf428b80430a0a16142958213082a104c291833d09ae128428580db056a01a42d1820300e611ee1ab86451276001c47f43579262001c47e41158a56084c2b983570256043c15f8a5901b204542a581a70f221cb43b5873b000a11ec3d4450584260f34178812b0a560afc52c810f022a069c2824111882e044421a462190ea292c448446d88da23ea2e8c5d11215171e49b84b1122911b62e3892a811f08bc1148295011d0fd623683f51559183e495890b126e245c53688f28c0b106426a849c8c0703fc4a54601932e275a239c473028d17fe499891308fa23f22fec027004a09222fbc92d111e22f40b4893d0c5e1ecc4b984ba8beb084413c82288bdf2344470847d11a910fe49388ef15c610fc1c743dd8c520f721ddc66b077612820dcc615037218422f4c9d711e51796509853e8bbf001441487bf0f221da439d862f08060dbc4c5422786de089a17cc24d05f1176656e88508ba3240c25888f6884f109c3cb40e7800e039c53544cb899622122e3c4b112210a2e145822c83d716740f585a28b8716dc5af45af8c5e1eb43be85998b321e5a2d6c8ff11462834438429780e2034414b81328b4b0fac288866301650fc6335849d07770fc41dd4111893a0444251459396a2160c2f78a4085f31cec3dd872d0e3e1e443d482f912b5164631787ab0eba163432488bf118227ec462458d921624ac4fd88f28a8b00941224111822203aa226c62b0a8a092a225c941089622421cfc93d117a0e7c439896d04c22622204cb5106be0f4c24e43818292228a155c4bf071101ae49088f9083629aa021c06b0a92010c1e9859108120e04291852b0aae15c459e841706f20aac2c6438180860f4c03585910a920cf41b1835f097e130c21783a30af60da417b830b063604cc41480250f2e1eec39680050e5e01c42db851907021d22204c04307a601ac2c885490812148c2958571167a105c1bc81f105570c6418582aa8813010c1e9806b0b22152415484a7067a0d8c1af84170af6158c25e859303e20c5c185844d08120ccc322802f11b510263e0877f0811164e109872a82b3084c0ac45918ad211962ba835e88c319144974399834e168a184c56d0af20d7a035c06b06d10436291862a81f7069c0f840d582721cbc0ba879080d7010c2c884bf0a920c2c03580d50ada1a1a06ac59100d614ac291854906160c640218379082e0aac02185910a9201ac29183790b26152418b804301f6164418d806b06b200e425f830b098604cc21783d30a56043c15080d5021a101c2aa8549062e0bdc19e84650f661eac3a189590a42191448588a311760c24438410d882e1384056845280d7010c2c884bf0a920c2c261831b02660c5c1bc842f01f60f4c17b839906be0e8c236806b021a05640cc80d50e921eec41487650f2e1ea4129812508c21e42086c1c1039a084c0a7822b058a0a94086807080d7043c03545998e5e1e2c002406b86160bdc3dd8829004a1d943cb879105aa033403542ab82620aac3154593834e17c42cf446d89c211b2087c213021d16462b380428b1b07a40d3859f0b460edc3034567867a129c2a642b7916a16ac45b42ab856e0aac0e940fb885203ea2a6c82314d61e42035c06b0e910a0e141882284bf1cec3c8872d0f52097c4ad454b845e08a413d808e8a3b03d407b822e895712ac4504405926623cc485892b080a24da274c27b09d1125e32488c287731e5c19182b98ed61364397405791fe29ac49d40438a0e152402b852300860da4157c417055e19a42cf82b70c550abe20b89f105722752021c36900ae148c2a48507008619a42a6859f092e0adc4ea40438a920c2c18b850700ae148c29582f70a96009c01487bb0f520ed42928043167a15cc39d87910e5a079612d895a821f04ac117405786d2199c2b38417093a1cbc5a8879706a6141c2a4810f13e20abc3cb8029004a0e8422b83af034e011c01182f7067a0c5c18587a90f7607941dc878312da1a7c3d989450f2219b42bd866f0c76001439688290266052c02b43b996be14742db8139077200122b3c5490a0e0bc42a5854d0cd20da22a9c5750ac6181a2a6c59d0b42189415d84a28a97127425086250576168a213c7911046135c213454993021c7a269c7bb0f521e5c39d872d0ed6001426981ff0bba16ac5ba45478a0a12721dec7770f7e1dac3b483bd0e7514d64658649127514864778889124e241c290886c8a4b0f341ae405d804a0172213c427105114861b78b328a2f1e5c4118829084e1e42283cacf0f2d141602a83ba89e7051c056802908a913a6108822c89c70a4411544dd82b2074a26dc8ef08d311a449340d7804a035a26cc62f12f2210a269c16912c1112e22588b9049e237a225c94112850e7e548893e86cb0e7c1e78364822f112c1c2410f822e043c4f844cb83fe235a25ec81f097a248a262c02d137d12f649985a9126d0e361c6863083e310ec20741e983e207a42cf40eb81d6037225dc90d125a273447a44ad8f0a2a5a255c89d112e227c20288948953231c46686531265126606880d301de024223dc5dd136911b620c845088d327ec483441b8836) (q (ReplayFast.packedGroup 6 0x95412487a8802f10fc00b40fb8086169205cc1750a3216c406840919262247444f8889116a052402c4017802e001c02181f1067a0fc402983b8802f001c2a480690086148c2aa855b0ab207c453983f109ae1e443b480b3000a1dac3cb882915a6176c2d58268800f1524154806900860cf43148417000e02e4048820f0aea15ec3b28027004a1cbc00c815b0e760014396824b0f52028c00b4091882e001c05c84190c521894021833d0ad215c42b785250122167431680270ed2009439d87bf000a1cb42ed866f04960dbc41487a9080603560b485e48123189400384170a562cf402480b90a9201a402181f1082e02442b785710ad2106419e866f077618e431d867102660f8c06486450a42267c2ff40c98c1e274c20240b98aae158c1074007882e001c1788625017220b405c80c903e103461c0888c8193105c2a540b9800e029619e83dc800f106420b8043000e0e8424180a5045e0da2052c417000e0e8429284190c52189403487910eca009c3b480250f2e1cec3df83ff06de18d43d989730c8a28cc3b54007882e18a40348043067a02e42ad855900720d7402480910f22208c3b28027004a092c00380a50a2d02ee04d80ba8173106420b86290c4a01a4021833d01720d742928049012203243c8802310461d940138769004a1e5c39d87bf06de092c1ff87a90c6a1eb43d987ab133a19144b9875d141a1dac53187490b3a033409785db02361eec29f82d5046a26ea064c417082502e620b833d082602e43c8828f104502e62b983a30c5201a4021833d0f22208c3b28027004a092c00380a580fe1d24066812f05421262047c92f11b6061444440698a92010c1098069011e0f4c217837902562ad4087408f811e18e4052854900d2105c04780c9067a051c05c85630aba1594002872d0ed21cbc3cb88290e9216dc20184c5107d02e60348417086a051c0528549011e0324109804301722d441af840906da034405b84df06c20ef45b8845481a3132420b814704260fd431583bd0ed21cbc3cb873b0e921efc3d4836f159a1d7c3b1877d12e6170c51080050aee1cb205cc08b0192084c1aa812b009a0afc31581a70a250296035808f8a9201a420b8213067a023c1d0842d014a102405c80d112ce141a068c21301aa160c14582030912138434140b980d2105c04783a10a9210b4052850308110296295835b021d023e2a48069082e010c19e84350116023c06480d1014a15842c980b8814b01a420b8435011602940218549011e0324068840916a22cc419e8587063a1e443cb805509e613b42d282b881a3084c19e835501a10326109810c811f02940348417086a022c0a385490426010c19e80c9011e03ec1e68355093a160c26487910e5e1e5c3a4862f0f5a1df4421876b06a6061e39d8769004e0fd42f887bf153a026c14287a881f7084c068c12b009a0afc0d380b98f220344397408f8192084c291852b06b602e4095808e81930cf41ee82130a560d641ad813b0256013412682bf034e1e443b4879710521cec002876b080617742d58990814b010c2a48069082e10d405280c90812135c1b440c98192105c21a80a50116051c109833d06aa04ac02682bf034e1dac0128547089a135c325839e8193105c21a80a5028e03245a885830812181426487910ed21d2439d87bf153a026c3d482790bf9032620b84350192022c10983550ce604ac02680fb057d0326052808b082e084c2be83550256013415f81a706d2135c2a340a58116084c1ad812b009a023e15f81a70a0d01a619e8069094e0e24208856f0a9901a60218549042601a41d0820f06ba148c2958049030e2aa404785570aaa120c1178680811f152410980430a0a01a41d0820f0a462aa41ae80490a560294241856907d6023a052c0690742083c29585490426032431f847f0149032602185490a0a01a41d0820f06ba0124295804b0a460cf4064819d03e2135c0da419d816a0da2064c605090e061c10985850522080c03980c908f607ac01380c3841a0672034c33d0186083c034857500d60d5a26cc829096223f21ddc0db09ce0eea1abc8230e5e00143cb88290b6e29ec23e406b8cde0da2034c0c3041e01a42af84d90cfe030c10780690abe152426c83630092010c19e85a5080e12f4317806b0f5a0d5c0c3877d0272147a26cc0c3041e01a41b1804b0a92010c109843f045e136417282bf00a606b226cc55f0d0110fe02185a506d101a619e80690a2d01ae035892287bb16bc3c8406980d20d96339836881a31dac26c879680d3152402185050186083c1d1836300920d9419e857f06d2135c250850b01b619dc0348291004a1e4441180d1051f01cc00340c38a92010c28282130a4614ac06185690aae15bc59e828f0092023c1ee868507ea0fae1f58506884b191421f43eb8b46208c3b4873b000a1e5c41487bf056a12c425084c914d10f76337862d03e10ef613e8544818714ac2a4804301862bcc2ac835d0092061c1ab852b15e61a021abc687045f135c08ac3eb0a0d030e2958549022a15ac1ae8049030e152c34185490086141408a852b0ad60d74024854b079e15b4291833d0c0a20b406184c90779030e3028187093a128428580db023601a4117807301860d5c1ee85f7084a18bc00387b311f621fc455897314f108be109822d045e13a412682c90bee) (ReplayFast.packedGroup 6 0x26c423e801904e20ce4094436395ba265459583e502c90d86333837f094902de270846b016d0d760b5853a801b01e4006435b8a36003428c43578d561cda1aac477086102be20c80ae86a7082c1d3421b8b6e12c431783770f5a26743de8423043619720e8c1d106f105c60b88abc869f11dc0a3426f897e18145a8826e863b0ed418e426f897e105c137434380ca017c427836f07290ba61748282866b125c49141d38b96074a18fc2eb029e084c114431d8c3e0f5a184c04704260bac0a78414833303d428e819904550bd632488be85e3248c47989ff11fd0b9e41184b110510b0e026812b01ea08c2160c213066a01320e9c2eb040e069c0a781d2857f107c0b242bd86f20eba15cc21302560a0a15ac5c9076a10341aa84c107ad0ace4f88b6300a203aa155c379034e168424a82c4851f0ed420683d6851704a4510428385820afc06c8282850b23fc1a7805707921462141c1a7009905ce20b846f02e507d635781f515f2252a13cc34f0b7e1462137c45b086109a6497891315c6184212fc477049103ce29485cd01e5092620b8946844f11641cd845283d7089c1bc8b4e8117105c04581ea846b105c25f8472800f149c003422f872e128431485950589089e1bc89f08447088c4794209862e0822111c8e5096223a2107c7a90e761e4439680250f761da401481ed128a089c3df420985ee097a0f5c3790871073610a87a8838317cc5e84185856211620b9c4bf086104be21884390112122206ac02901a904565c38378821b012c18f410580a62ae206ac02508b101a60e682f48087010c0038069022a0da2061c8f51232041449c4007800e0f4c06180d506c503ee097817c81ab14ac29180c3000e0f4c59e80c30ace001a064c93114d623f2061c549018601a400383d301aa0da4021863b036a0de421780c906be15ec15485fd03d5035603483690086030c33585db036a001c25f8429082e0cf42b8856f021a0fd42a482150f5200143df87690e7620a4396840306de0352064c10f0426070407d40c3867a032406183dc81930da400384bf08520f4c021833d0a460d641fa85490186061406484070c5e1ecc3a18172830b12fc1bc81a7073212540c286868187010c1b48069036902de014802508ad01a6034800707a602dc061856f06c5030e05b8411000d02de05b84e109aa001c24784290185061617482c2816f001c1e980b7030a0d8a0f3c64511b5061600383d300d202dc291852b167902de05b806903ce001c1e981850412158c1af420d83aa21c2104c1e7016e0614003837900d2010c24983d30a920aa45c38213042a0d7c2bd81eb8eca1ea400c815b0e5a00143cb872f01461cea0c2c0690cde13242ab8829000a1efc0c2873a816f02dc0f582ab000d07ae0f38069000e1244291855703d60fdc2ce81f083cf001c034856907a61192097c1e7025d07ae2808006833b2de43e040698a0e001c021854900d21244253833d033a189c10a87650f52168c3c88255034e0de4141419d8926123c163810d034e0de41c44173884a20a20acc7ab0eba1632097c1e303a503ee09582be807723bc4ab8468802f0d0c4eb40078a0e001c2a480430076005c24e82b306d219ac2cb862a818702ac05b40178186132401d82c9002e001c034833d06d219bc07d84e110521cec3df80050eca1e5c0c283570e5e16dc28c877b0f061d7438789fb0ed20e842bd84350e5a01cc0a48222818700ec00b80070a9215a42ba8b51025d00ee00b80070a9201a402181590076127424f83970eca0094029805100460154014879701b2069c15f89d1042a1164061866f0ce220a43dd8b9d0c7218ec0a5808d0e9210d40e288228187181c2a9855716a100ee26481590086152400b8007055201a41b4866f01f61384414873b0f7e00143b28027004a00640ad805300461e5c0c2872f033a128c0b98627057e092c01d81a70f52028c31d867101861cb20cec72f02b60064154849b16a2271c2bd87a901461cb20c2c33d0ade2d243b441738b460af43154159802e01be3368368802f01bc00b80a4825f128c15a86190b41046e313849b0b35005e09784c90a0e005c0348043067a056418485790092012c3c88765004e00943e5815b0e761da43cb811b0c621ecc3d587430eba05cc313824b0f52190c3bb84e109ae1efc414836f153a2d1454a838f07f625d20b9c0b506a505660378069067a0da433a817280df04bc00b833d00de15b42b9836909c2135c2ef406f8a4604bc28380170a9201bc0ac856b06d217c4270859d0f7e1e4439d872d0ed2126c1b7862f138e1ecc10487a880df141c0ac8369000e148c2f8859f00a601bc4ea4159825e005c19e858506b2109c1b4412f800e01a4021833d093a0f34097815906121d943c8811b132616620acc12f00d2141c2a48007072e069c00b8043067a15fc0c282bf13a2056430d81d2830b0b9c0b9c7910eca1cbc3968463029205ca0bac5f10cd504be03485070a92001c1cb81a7093a0edc00b80430a4614ac2cf85db025e15cc2928185057e074c10a820500ba1e4439d8769089605d20c2c397034e167c2ed82b305ce1eec3c8873b0eca1da4137826702eb18c430087be825f15242838007072e069c291859f0bb6005c021812f057e08543c8873b0e5a26d43d4412f8a0e152400382b313a9046e0128027049a))) (q (ReplayFast.packedGroup 6 0xee31787ab0eba1ecc4b987ad0efa00ec02b80f711d5019e10984170e5501262498114807f0da402284e1099219cc01b8609007e18bc3d687b30f561ed43be89c312e61d743ba85d900920e2c2bc8ad500ce1914401892b1246238447f89171146242c142888d017229c418383e5057d019e499889f10661fe446d88fd016a0462024c62f0f561d743d6803b02ea088c2e88645019500fe1b4804509c213243398037083a18bc3d687ab0f6a1df44e1875d0eea01241c5857900ce0e2c20e811d15aa138426486451006216c47089171146242c44680d1060e09ac22785b3018e0d4439b803f05a62d0c112406795aa1df448e8933113e215c3fc8889120e119c5958bbd0292031c2df817080930124322815880931eac3ae84da808b0da430c867301d600dc0ca8045071615e402480910c5e02b4033811d06d21ecc4b98579071618640ca8645100620f442d892b11c2242c45d888d04b605a429e83730251019e3d98973123a249c42b88330ff2236c47e8889116a02d4064825b00cd02b620c8025044d024610985790c32065430e80430ce6105c317825f0f6a0a9413a8721012202dc40b4091832a25bc056822680930da401b80eb0c3201142bc81950092118c3d98973023a191449588a311762234525858b04d50126499889f11b60b54048404586d203ac30c861d008619cc01b858302360114024862f06121eb43d987ab0efa26744b9875d021a04bc08e805780ae174432280e7122d04be05a817c821b1064556849f093a0aec02e83b30581012620b8157025d01161b480eb0c32065433980370c12112c31887ad008a05d405a8157021a01220abc41900aa017205ac4d9126501161b480eb0c320654225811b006e105c4f8849d01b60ac405a8045023a04360ab8630808b2474499889f11b6099c3178045021902d605a8451032a2f3a08dc037094e046c31787ad133a05f408e80578c8a23fc479834d00ad05f648e88fd12d223ba0bac17d02ea24cc44f885710661fe446d811911f905f63f988531056248c47c88d70232226a0bac64511fe0e44479411b8b061874021861906d219cc075803706f213040d8811b0c5e1ed4390810d029e04ac18f810f0bea093414880b780e602dc322801191c2245c45d890b002221c205bc0b7120d04363db869f0f561d744ac87b30f5a1df408641578c8a200c42d892b11e622ec48587b312e60dbc29e89d70bce1eac3ae87ad0efa162c5318519068225d2086c9730ce618640ca81b508960bdc5e9810c823b1914491410d924e241c1f2810c823713041bc84c30b060da44b78aad032a0bdc08d83e9029e043c21581b68237105c02e83d90362112c31887ad0f561edc3be89590d3e04343228417117608e4049802908b1043648e89271266227c42b88330ff2236c48988ef116a0cac08e810302de09da07bc91b13f6241206ec0dd145903ae01b84a881cf24ac47f83e51246287c42d883d100623cc178858d06de275c1a685b509a214f40ee80e70d7502de46d891310da22d4008c125002102d61138184806f18741b48675006d029e0758b62806f15241b480b7006e02d40c08579014e03d626484e10c5e1eac3ae80ed8ed21cec4fd87be814f19cc20b85f10c120af40d881a70b4205d41db82f7062e1eec3cb8829089618bc3d487650e7601743df80a70f5a1ecc3d587b706f60b543b4815b0e5e1df44b989590d3e275c08e8103065207740e140cb93f624aa05bc3690cea00dc1b486090ce618bc3d6879705ce056c3b288230f7600643e58118816b00dc3cb87650f761cb439781490189022e08d81b4806f187401b8043016e02d4023808a816b032c02584c10169032e02681d30a9102de1b4867506d200dc2c18043056a17c42a4825f04260ae409582ab05ee0c5c3d4872d16820e3413a873b0f7e1d2404d81690f56256411e40378c3a00da033c347051500de1b48675006d012620d8922806f15241b28369006e012417680d90572271c17b879710461cec00c87cb02b61eec397802500521ea4173862f03da096c3d987ab0f7e15344b989590eba0d1c16b4037806e02d40e98066816b010c18e804c80cf00dc0218583051e01341b482130096069c175828305961cec3dd872d0f520bdc0f2403786d219d44118365094e0da401b85830c5e1eb44ce8067091602d453580b7069a0cd205bc2f511e502d610980b501ee066205ac10d0be202d42638625076a16841b081b50992061c3a440678522019c05b80f501ee03c4118819b004a032a05bc10d052217c405a84c705e6189c1da82290b42014c02d40678426019c07a80f709c5019e1098291021a129c2f880b5098e18941da85a100ce25c410140678326066c1198361036a2ab4273810b0906052a01bc365021a0da42f8857900ce02dc01b81ab0b3e16742488345036902de2bc810d06d2055c01b804901da03dc16189c7054900de30f8579006e043402183690be202d42638625076a16841b081b5155a2a6c24283a680cf15e41b28369016e04340be80f501ee019c13d82f88357189c0ab851c82fb04342f884c7076a168402981aa816f18bc3d6872f133a15e41b2810d02ae084c1c583690be2147405a84c70c4a0ed42d081a902fa18bc3d587b50eba1dd441480b706c206d42648add0f2e1eec01287bf0e5a092c3d484410e76) (q (ReplayFast.packedGroup 6 0x22640da84b1084600ec08a80bb93ae225201dc1810fb620543c48861024a01dc0c6889113ae1e2436b810d147e026c34481c7017d000e2a4800d104602ec48b885b10061c5428a81b7111a098c001803b117605bc0b481ee80771e2414d85e880071e245a9883d10061b5c3aa8871007616b403f8125062612bc0da89db000506de3c486d7002204542f44011922e21c403f8265062600440498215062e0a1c12240bb803e003441180bb10510406322888881771d542588b110ec22d6423e81c5136215243c487410a2a040401581b50376070c1c5836f068602ec29f81b702ba0a2411941c38a2a2b6c5a98a3f038321f414d887683771e240da885f16a6275c56d41b586e614e2080c755162215243a081b5053a045401f8101036e085418b8544836f1e244eb88a8836b1e243aa8845020202440c6c287140e08ca080c7890ec21c5428485390a760f941b9894e81ef063445b40bb8ec21104266844502021d5458889af0f12253c2a0401f81760cb4414882301761d5400689af01ee06d43b08715003d06d63aa847d067a10ec1a581658ad206a207bc823017600340d580f6821312bc56d40f78eaa24dc2d68569036902ee192800d01ee208c05d80eb02121d544d887890eaa12c4588866d10b2222c0b788b7053605920b7c78916a61c540b485090a7e040c17d82e2817702ec41140f782de0cb40b7800d104606dc4b18755135e1d8438a81bb003f216c49f844901ee110414d837506e6007c45d41bb8ae21d5423e833d03e206a41a541b7904605bc0068709036e245c43482d513ed06de0d585710eaa24dc2d681b5867a06a40f841ab838a190c439416f904600341928789017604543368165887a14e205dc0eb01760426336891481d719b449b40bb838a02e6336886e815f281c01040ad896e12d407c407d94e60a1c0574041880212d427c8a57005d00ae2dd8401096a18442e9802e80430854518401f85fe093c0c9401d824a059c59d807d0176108a009c021003a007c34d400d8eca00ac34287970e5e00ac4118549002620bc42a891111b211b449482d50b6e19743e087550e1211f41868423069a0034476827f090222cc14486410af62de44434013802616dc02087c1105212c401787ba808316dc3bf87551372146402088d5103a212c25880ac808320a42db877f14a2071402080b91102219c240857b0211010625887610eaa1dfc2118ad916222d640b240139212245446e85c705aa004c3e080570cb9004e16a8859106e1ff43bf87550dee1c243b0878908fa071456b842315b22c441a3834d10de03ac47882890902085418b82450c82024c2bd84430082222c26882630025059616a85b717f626e41ad87c504321a7c03140eb916e2164006827e805719b419687970cda190c304892d1202243448c88e3124a12c40e2887302ca22f4144816f11ea0dbc1a689690f0203ac3a88757027215dc4bf874309760e4c0ae802b034105be2ba8ab682cb240448c82d5096221744208807121a093c581808103561dc43e081670cba2e540b285bf0d5a133435c816f05f6040c38989c3002a08720b2c96509f20f0c0b283df07b61e8a0d5c901123212c4581885d10821d543848433001a08720d2c151034a06840f1817e8353143c59a419b8cce17f2001c00f012e000a0ccc6890dbe1cc409383bf0806003a0c3c5b9172105960058164816f16dc05b4035806a061a0c9c239013e02741f6416595ba05920c3c477052d061628782ae81cf14dc07340e5849e0392065c02301950436190810c822f0fcc08b417d84261d920bac6af0d5a252c0b18688824f280427c84ff09a2049a0b8cb47001d018e03080630661020604084b31605059e268811f09f5058e2f1835c812b178c04a853a82b31adc19d8441099a0ec20abc3010bd61982062c015018904be3148129804e0094123411d8b52058a086c10d04b2218208dc6fd0f4d046614a880a822b0a7440541138e220964511410d849e094c4324109853a190207bc4490b1903b643a8a35112503ae45288f514ba223a073c8a11132225425584ad113d03963e9810281bb1e6c4eb403b807621c2069c05100aa0372065c02900aa0d4a064c417097e11c421840b99212240c47388f70b6e058205bc25703fe1c943cf87c1141e28d453e8bfb172a178c16c8b3a816b294c3c340ad88460036040800c814f244c092886c812322ac4488a0110c5022e3d489450f75019e084811301a5015e5db872e808b06ec07282de807723fc50088a2806f0da402b8067127600dc1918045081500de01b803b00cf14d402bc03706d2015c26484e10c5e1eac3ae856b01d9015e01b805700770da401d856b0ada19d41074057806e0da42b5805709c213242c8405786d206d430c861d006e001c02b84a880b7029c4f840578a1e07a42cf805b0a65011630e81a90bf20c640e0808b0b4100de3c883690cea00da01fc8550686213201dc317036900de07582a9006e18241b48673008a1324270803f042e019c31787ad0f661eac3da87b70efa25cc3ae87750d3e176401d838b0af2015c3228803107a24ac49188e111fe245c4858285111a03f4221827102ce0f9404886af0c0607d2048c5b50f9d015e31787b50eea1eac3ae87b312e61eb44ce877d123a249c49988db122623f44448907016a09e413883630845) (ReplayFast.packedGroup 6 0x19b43b788590029004e32f877102ce19140098010802f009c01287a9039a2a0a009c66d106d004656e84f907be04842f6400b8a2a00443b285e10bc612c42ed82d5049e0204581800b00261d5438a8761002e01940308063169613fa00bcb590a1211f416a84b1049e2c0c03c800b01021af439a8017099219ac17b810302da2c2c2de81fd00ea00ba00bc4b114d2031c00783c70081004e16a85e30e4a1dc43e08063005e183430585bd0b760ca427c86af00262c82008c5490eca17842f185dd0962176c00887550e821d8423e81c516222d6419e801d002e006c221850f0992065445a401d803e211200dc0110ec22d643aa85e10bc6176c00b8443088a13241b78195012222a42b7811502a9005e16a8a85023e059c07f876f0ef21ef434f8183005d00462f085e30bb61dc43e08167005e182c2de85bb09fe13e40098061024613244a581950fbe1aba001c7bb000620a2004cb870359000e3b283690022000c3e0879f0ee21c9441180090036093c00b82d50962018c04081671606002c0098a6f13ae13343c3899d138606f413f805f0029006e1b78017096200bc0b3801314de275c0e284cd0f0e1e344ce87450d6e26bc56c81bd08fa2c442118343088a017c19f80a1002a1b3c36886af0d1a1acc0d9816b026d005e446812d01d5002600683690022000c411801d049e1f043cf87710e4a005c16a84b1005e19140318b0302ce169c009801b0012292c3c389c30131006e43e88890ade006a00bc5151006223442d883d01d6093c3cf8725146a07fc5078615004200ac3ac8016805710040ff816905a20b4c35a8b3b0f260bec2e2858f03c1005e1fe8401049e07fc507808106520bec35c80171675008625984f7037e00ec59d401d801a0da400880030f3e1dc439288230a9200742588167038a008400480b9054e0a6c33688b68013071425882d50056065c00440218382217a004cb5d0026098c0ff808116061854198800b00f213d459d86af0d5a1e8c04a86a506e61e3c00486890dfa057a00ec88d11e622ec03f856f10e203ac18b821503fe28d440285a70592271c165804f0fde092c29780fb0209006e287801a802f0b3c383803e8023208c001879f0ee2004442388150fb6007444a8017064a228c20184b10c2213fc0b38a490b76048c266805e802f225400b88a4803b00443ed88151046000c3e087710e4a00342a48021064a0454451886109620ccc092850f09fe01f4448810d007600742de8b9280770bec0fc832e80430044196401b85aa14bc296833d027211f44d1827e8023003441180030f921e7c2a4801b0042024c01d836f135e2b644eb878d0e421d1435b801106860f045ac89fb038a1334268805f0171024e00b81ab127d00861b78549053a00843368a4f06de26bc56c809313ae1e1c3c6878f13861d1435b871706860f045ac89fb0a12133402f85c7126e108c16a809881272b644d7836f13ae1e343a286b706860f045ac89fb088a1334268809301ee017e201805e8043008401dc9530ea1008656c801710ba21041b7838b004222f412789d70f0e1e343c789c30e8a1adc38b83c113f6142426680970c1200ec16a84b11606026600a827e812f21744208807127203e40614021853a152410a812f13aa07c200dc549001a208c00187710f3e1f043e48021003501fe45d829b11e5017e07c8614807724fc224836a804304543b4401b830202bc01d807f04ca049401087510eb625fc3ae86bf0e1e06d45ac87cb0626030404b801b0d461a2429d81351499008601d812504ca01fc0c0851500421d8c3b389730d7e06d405d403b90e6133c325866110da0bfc287807d10c500860d589af03021454438807f04ca04945008a0d095e0cf40848a9900421e3439080c100be006c01d86a5018e2bb427881b9088d0086092826500fe060428a81b50076003c06087370daa1bac4e180bf013214ec0ae8025004102665ac88bd1092133c04c81570d2904260b2840e817f099451f89f7149a0b440a640af8a2a02fc3af87630ece26744b986bf031a00440e2880f015d02fe05f87510eb625fc35f870f036a063400882d50962059c29d83e513ee1f544228863129e093c5ea40bf8ae202fc3c6872100220714258847d005e191419e85a714ee21b205fc66d16b214540da818d015e09940e28125141a24dc008885b11762a640b886d301361cc44ac8b7a815f06d44d780b910e2218c01584b108fa28fc5888ada8007208c00685490eaa1c543b0878900062354425881d0fca224c28a81b5017e238c26785d713f611044678367015e21ec5a9810910ca0a6c4538251013e05a404e823706060b8a084ca01141a025c08440af919e02bc432848116ca0cf42f740af8126026c05788a6817f06d446a8893109620743f288e10bde12c45008b1110ca02fc43d866d16a6237434486df0e62049c1b789fb0a7e133416e4127962206d456c8515038605c420087a50eea049a05fc11513ae233a05dca01141a0304257803a807f1a8c3568009028a064200fc03f05362122001c01f0c12000c342403b80360d5c0074003803e208c006854900061d54451889908fa12c421187db102a1e243a08515036a00ec43a8b53017e218405d87890536188205fc12500ee02fc0b7c36f107102fe344873115b605c42008a5f0f4900ee3c487551146)))) (q (q (ReplayFast.packedGroup 6 0x2d440218429020e127402a804f0c720e14020866715c1010e5ab801f80f21902004c003007e002401980430336007a024c1d50009007e0018671070618e433685d5009204c400f82ef00ea006a01fc00308f207dc01f4075835e1372035c2690c22184c07684cb14b62cfc441404982f2068a021c417003e0f52004c317042a09140bd804f001100fe0018671082e11e404c8b570db2190425e85d5008610c402488c7007d01260018417062e29cc10a80490a8619aa01fc8e1111a248c466813d114500f6324802f1186067443c402b882e0f5200fc2110251006e20b81ea8007000c009c54900170c5c01540038f2e000c003c45f082e02aa001c66d0cde000c003856f0125001e20b8549000619b43378671000e014c4ea87bb0e761efc0bf8213002e20a43b480230eca0dbc00282d50806002c2b8801f03461d2431e809b07aa0cf41b8400b882e014433788290cda275400284030f7e0dbc33887bb04261d9400b824f004602c4287872d03fe02e43a48479015a052c066863b00e6055410f833d163d001e110866d0cde000c009807d0ce2001c04b824f007a007c230803f105216ac2de85bb120e23bc43680a706de026c0058081099a134417d801b13521c6403d403f92f6093c05d401f88f2007a01ec66d0cde000c009807d012e19c4003824f05aa00e423080a108f200fc2d5890711de22241b7816914421e1c3c789c30e2e1a7c10f823b011e01cc01e403f807e07fc3228913120e23bc514836f0f3e1e24510403f80ea220a009c66d0ce20264019801309a5000e33887bb00d611d42a4866d0cde02143b282d500aa1cbc00b8057004600a400a857b000600fa042c5490cde19b4035841708ea084c04c80910c56208439780170e76015c41487bf0e921cb400280190f96026c0b4823b0e261c543be80b7094e2d7a035c6710f7619bc338841700d611e402880ad016a01ac04c866f0cda1d9405f84790b021904057824d0e760b54336867106221cbc2db8085133221f2042c36f082e021439640bf882e19c4337847900a202b404c866d125222dc484843d123e22841278085111602d614e8023029502b609980ef01e210d2042ca21029202d203fc949005d01ae2a4866d0cde19c4019806b00a605fc03f80050e7620a43b48017021a1d243df80850b6e1cba042c09b024a100c3b282d51776271404084b7096a0bec17e872f0032056c06e80ad0bc21df44a581870d5d01fe20b8213010a0a4c3158379034618e403f8430815b100c3b7879d163213f427f8a2909a202b205dc2430c8a21b4483812506de09044a8809b0016176c5e580808017002c3b68acc812f22bc4548097115901ae2a4806b0e7502e60b4802d031e1bec3a2816f0f7d02be45788a9112222c443b84030b6e2de411f406b802e1efc3a4876900d61cb2050c64510da22d448388ef00d62222049c0550125026623c8417028e022414a81d108f20a5412480430c81025e45b82b7048222d2003c8dd11b616ac0034093882e11d459b835909820e1c10583a4812311d44cd408790de22dc48a89091192044c166408585260c7a003c8dd000e236a040c2390e220caa03fc085008501f6073889c800f236446a800711a501e62ea804280eb222443e8241110101ae1b7816904ba026c0fd8a2080030da4336806b00010136470888d11e6083448b400186d20134000806f8cc60df2026c04d00d700042b1855700c201ac0008369105202cc411872f0ed200142ed85fb023a1daa032c319066d0136035800100be1894288850d055a00144148029004e008c41180550e5e15442ed811d0ed201341c483a907a2082a004c009058d0036006892280c7069c2e5859e80c32f4c156405f804e00a42a7404d893a151c0148023062a0ea2020c0270a9d00fe4cc872c80030da4337800080771e7c51a81008057085418740218a62073c296401f853a2b22000c00106d2138400ec41901a9006e3fc883310ae1aea00ac3ad07560f3c10540138ae20a4c0d24011804e068a006c9331146238449b83e11119002e48980a715c613f2001c24f04ae21d2000c0010ce20da2000c7bf00de00042a4800304261a1402987970e5e005c013882900ae1eec411873b000a008c3e5801905ce05843b4800b0e5a02dc12b81690efe1d5438a851b084604e4039822d052a2fbc11d400b852615ec0d1400186d219b42a480030002002c00680110ae2134a008c0030046009c2698293034100360058549000600040a884d2801715240018369062e00944d940078482233a000c2130a1e1eec39d800d002200143d488290e5a00040ff825702d215bc0038769060a1d2414a800b01e60ed429980150b390006109850f001a00143d488290e5a07fc12b816900361d24009809b099200740c581390a5e2b1c2e780010256147406c822e803b13ac379401b8426143c006872d03fe002c08c89eb158e1da400ac5db027204b408d818a8023143c00840138f521d243cb87bb05ce1f1a008c27d0426003406b400b852a002a006c57105260b82005c213025604ec1158153010e0132001c7bf0e7620a43dd8549001a000c41183690cbe1e5c005832505aa005c0098011099a13443368859106e1a543cc86450bd9004e0ec81df03ba0392008c2d50962093c581865f00261c2438a876104fe14245ac86450022) (q (ReplayFast.packedGroup 6 0x58c5744009813a0dd41b9809f129e18bc3d989730f5a267456b80090bc614ea006c003000100261b9809f013a05d417185b90282278a001c0110ce6004433a8549001a00240088507000600ac00a837909860ad40168023005210bc21583aa801b141c0018009002200ac01780150a920de400885f1098602a4001800d034e0df4313802700461684335849504120b141038069033d005600886750a92105c0048015069e141c0178011004a00a40f6849f056a0af406c802100e600b200ac0110cea1e5c1f784170a0e000c01780110be201443c887970eca1eec13382d5004a27943d689c3043e01cc10e81390046009c004802b06fa127c15e800b01b2006c3358015041100be008867509ce139427084c900060024008802b0a0e17c420b802f00a60c8c1be802510521e5c3dd8023153600cc3a4808908ee02b4066403380460df41398a3d024a18cc3d687b50f6e1df43ba869f09fa0fe41d4813f067a0d6439785190b4e196c1ce81f3066100be2a48009005e0d6419e84e10992000c008802b0a0e17c42c4848d0f221cbc3b2801706fa20a43cb87bf0e761eec3e5801902b60f2c4a082d50f561ed44fe898500b21d743ba85bf0b822d0c58e81430d5a1d1c344837302b100be2a484c900060024008802b0f22005c41487bb004600a44a0863307520eac3da83f908ee1dd45058748805b002400182130256002c087802f0456053c09982a50046009403840218006005c3a487bb0f2220a401087be803704cc23b801a8057157c01b401b806a0a8406740118022002458a8003014a00440b98008802b067c0d0820505450046001800900220d640524011802200542a484c1000600ac016872f0f221e5c215800506ee04e40874011882e00cc1ea800908ba152400185070022005402083790362129c3a487650f221e5c414873b002e1efc345826d0f960064002815b01361eb43d987ab0f6a270c3d089590eba1dd403d896b04762db435081691516006c59d85db0e0218541938200806700cc00a402b8196002200ac0110a0e002420b849d076a00541a78b4116c601cc159850700060ae43c8830b005500560088015001100ce260800908ee032a008c54909c21324004800300a6005c19187bf0c5e1eac3ae80330982004406540338c5e1eac3ae80170012105c218801188ee004200ac41706aa0052016c00906b20de42608153005a043a017c31b01b62e1a016c42b019500ae41487bf0e921eec00b802184c20a0200fc3c5077e13e2008ca370e91002600480030f21002600886730011003603182bc8013004400f800d097e15242838417001212741da82bd0572173c0c2400d8a9200240088507003e143c00382bd002e069c2e780250e761da43b282550b3e26b4006401f80a2002400884bf000e09bc00f8235005618bc00b87ab0e761da43df87490eba299200fc0090022105c25f80210006001c2be801104de141c00482a9057a1e5c3b2872f002e069c013873b0ed2008c3df805702b61f2c00c80050c5e09540518a2f0f5a1ecc3d5872d02721df44b98959033e16644eb81c903960d042ed85e113a20bdc0c940118022007c2a4402b882e0086204805a803f001c00180370a0e00242f882bd00aa012c2e5806d0c46081c104866a802300442a4401b813609845b681d680230044004850700060af4109804b05d62a241414015882e127c5978b628023152400480070006105c02a87650e76005c3b4825515160174006c7bf0c66176c300400980061e4407a80078082141a001c00708ea000c2b1866f0cda015401180290029001e00380090082000a004c009007e000a004c009082e007c20440098cda00ac0068671082e008421884bd094e002404c829d0f761e5c01e87648013105c01084310982206c0158009082e034a004c417004200ac064800d001219c4264801b002100ae3368417019200341268671004210c421b84bd094e01cc0158099053a00b449b88e1122e23cc4468923114603442018a7d14a61e72016c1e700761d92015c417004219c400680090006006c021829e804318f4006401f801a000c31d806e80370a4c1ea400d800600fc20b800d000619b400f842908f200cc33786710a8e00ac016400d801a12a2008c011126e021c46e4011918e0134491400d800619c420b800d0a1a155c0fb81db004211e40aa801b0cda198c01983e702ee0042006c66d005e00343388003006600ac337802d8ce2132439787490f7620a439680490ed100ae2b286d90cda198c0088177022e1542006c66d001200bc019802b009e105c001866f0ce200340ed8213055a1cb43d48817105200143b487bf0e921eec39781ff04ae01cc201802d013616a430b898f0179003600186710036011c31c808d001a129c5b1402f8cde00240018671082e11e401786d91036139c01c810b02950036006866506f9003625e800c809f000c03286710aca19b4008402b805e000c20b802b008701840ed403b85aa01fa017c66f0012000c338841708f202645ab86d9086212f401c84a70086019c006c66b0bb6003423081e700761dfc035879d0f7a00bc1994043815a052a004c0030012010628885fb01650026001803f001201045a8800b06be130431e8110808309f4144863d005500260018009007f14342ab805e8013105c001803f0012) (ReplayFast.packedGroup 4 0x1aba004c00109ae19aa003c1b5001d0006006800700020072003c5490f22002c3df801506160bdc00180010a0e01043cb87a910521cec3dd87cb0032056c173894500121ecc3d584cd12e625640088a8b0bb6001a008c7970006208c18587bb128a1eb44ce847d067a096c17b87b70d3e03a43d5895913f2056c00c87cb0c1200dc062801103521cba00ac0010a0e000c020873b0cd6208c3cb87a91052176c2f887cb00320014173815b0d0e18bc53583210f5a1ecc19e899d0f4225cc2118b47036a28fc03980170a2a143c00a817d0eca0ba4172822b0b9a0a340c48749071601dc56d401584aa005200bc003104618bc3d687bd0f2e0aa4397805706ee086c022865c802b18cc3d6899d15b21ed43ba8afd03321082008c7bd133a2b5c5ca86930d9a08e44b5809d0105001e0da83488003000c0008053105213843df800309920c8c003879705ce002400b83ee80131cec001882302b61f2c00c80110f76002433a8004801318bc34c87ad0f661eac3da8a6b133a25cc3ae8775018e007c2118443088228dc58e84fb013e0dd407082db0012058c56d40118e7600a40ad87cb0032008c12d894513f21eb43d987ab0f6a26744b9875d0eea11f422189fb08822c7407e84f902ce0cf4063801f0ed20dd41fc83a9006e00140048adb001e))) (q (ReplayFast.packedGroup 2 0x1a7c1f2800b0b6e16ec06f8659012a003417b82fd0012252c2ed873313ae001a006c193065218340da400b8f6625cc3d5875d07ca25643d087ad133a096c00084ef0532002c17b82fd00121ae42ed874b1322275c5d9803080171edc34f87ab12b21eb44ce80e3046e07f411c816d013e02744a58b0b0972) (q (ReplayFast.packedGroup 1 0xda4000866f0f22004c00085070cee19cc00180410f2e208c012873b0f761ea40ad87cb00320014014825b03da022c3df87b30f561edc4b989590eba) (ReplayFast.packedGroup 0 0x79717ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok974528 : (runProg 6 (evenMask 217) (s974528,get4 s974528 0) p974528).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h52 h58 h59 h61 h73 h81 h97 h122 h123 h126 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s974528 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3934,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1184,Z2025,Z2847⟩,⟨⟨Z440,Z4038,Z440,Z440⟩,Z1407,Z2269,(R u128 (R Z3312 u126 126) 128)⟩,⟨⟨(R u7 Z704 7),Z4122,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1543,(R u128 Z2464 128),Z3545⟩,⟨Z951,Z1780,Z2696,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3956,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1293 u25 25) u58 58),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u128 Z2903 128)⟩,⟨⟨Z495,Z4059,Z495,Z495⟩,Z1423,(R Z2326 u125 125),Z3341⟩,⟨⟨Z751,Z4150,Z751,Z751⟩,Z1587,Z2568,Z3614⟩,⟨Z1001,Z1839,(R Z2750 u125 125),Z3829⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3977,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1365,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z553 u44 44),Z4080,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1477 u125 125),Z2360,Z3388⟩,⟨Z852,Z1696,(R (R Z2620 u49 49) u59 59),Z3654⟩,⟨(R u70 Z1089 70),(R u6 Z1920 6),Z2771,Z3876⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4016,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1385,Z2253,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u6 Z644 6),(R Z4100 u126 126),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1505,Z2420,Z3470⟩,⟨Z900,(R Z1743 u97 97),Z2680,Z3719⟩,⟨Z1132,(R u7 Z1976 7),Z2812,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3938,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1207,Z2035,Z2859⟩,⟨⟨Z463,Z4043,Z463,Z463⟩,Z1411,Z2274,Z3317⟩,⟨⟨(R u71 Z720 71),Z4128,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1561,(R u128 Z2480 128),Z3566⟩,⟨Z963,(R Z1798 u97 97),Z2700,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3964,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1317 u122 122),Z2154,(R u121 Z2944 121)⟩,⟨⟨Z510,Z4065,Z510,Z510⟩,Z1428,Z2330,Z3355⟩,⟨⟨Z761,Z4154,Z761,Z761⟩,(R Z1609 u64 64),Z2580,Z3618⟩,⟨Z1045,Z1848,Z2754,Z3854⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3985,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1373 u123 123),Z2200,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z568,Z4086,Z568,Z568⟩,Z1481,Z2382,Z3413⟩,⟨Z860,Z1704,Z2639,Z3663⟩,⟨(R u70 Z1097 70),(R u6 Z1925 6),Z2782,Z3883⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4024,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1389,Z2257,Z3257⟩,⟨⟨(R u6 Z653 6),Z4105,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1510,Z2425,Z3489⟩,⟨Z907,Z1748,Z2684,Z3743⟩,⟨(R u71 Z1150 71),(R u71 Z1991 71),Z2819,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3944,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u121 Z1246 121),Z2059,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z472 u73 73),Z4048,(R Z472 u73 73),(R Z472 u73 73)⟩,Z1415,Z2304,Z3321⟩,⟨⟨(R u71 Z727 71),Z4141,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1570,(R u121 Z2525 121),Z3572⟩,⟨(R Z977 u52 52),(R Z1821 u44 44),Z2729,Z3811⟩⟩,⟨⟨⟨Z163,Z3968,Z163,Z163⟩,(R Z1321 u122 122),(R Z2164 u122 122),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z526 u73 73),Z4070,(R Z526 u73 73),(R Z526 u73 73)⟩,Z1459,Z2341,Z3375⟩,⟨⟨Z786,Z4159,Z786,Z786⟩,(R Z1613 u64 64),(R Z2591 u122 122),Z3632⟩,⟨Z1057,(R Z1876 u5 5),Z2758,Z3861⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3999,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1377,(R Z2217 u123 123),(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z577,Z4091,Z577,Z577⟩,Z1492,Z2389,Z3427⟩,⟨Z886,Z1715,(R Z2645 u123 123),Z3707⟩,⟨(R u70 Z1103 70),(R u70 Z1946 70),Z2791,Z3901⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),(R Z4030 u126 126),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1393,Z2261,(R u128 Z3297 128)⟩,⟨⟨(R u70 Z674 70),Z4109,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1530 u126 126),Z2437,Z3505⟩,⟨Z919,Z1757,Z2688,Z3760⟩,⟨(R u71 Z1156 71),(R u71 Z2000 71),Z2834,Z3924⟩⟩⟩,⟨⟨⟨⟨Z88,Z3950,Z88,Z88⟩,Z1283,(R u121 Z2102 121),(R u128 Z2890 128)⟩,⟨⟨Z481,Z4055,Z481,Z481⟩,Z1419,Z2315,Z3333⟩,⟨⟨Z735,Z4146,Z735,Z735⟩,Z1575,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3598⟩,⟨Z992,Z1828,Z2742,Z3825⟩⟩,⟨⟨⟨Z189,Z3972,Z189,Z189⟩,(R (R Z1345 u25 25) u59 59),(R Z2168 u122 122),(R u128 Z3095 128)⟩,⟨⟨Z532,Z4074,Z532,Z532⟩,Z1466,Z2346,Z3382⟩,⟨⟨Z845,Z4164,Z845,Z845⟩,(R u1 Z1644 1),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3645⟩,⟨(R u6 Z1073 6),(R (R Z1900 u69 69) u97 97),Z2766,Z3866⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4007,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1381,(R Z2222 u123 123),(R u61 Z3167 61)⟩,⟨⟨Z616,Z4096,Z616,Z616⟩,Z1497,Z2414,Z3437⟩,⟨(R Z895 u81 81),Z1733,Z2676,Z3713⟩,⟨(R u7 Z1120 7),Z1958,(R Z2803 u126 126),Z3906⟩⟩,⟨⟨⟨Z431,Z4034,Z431,Z431⟩,Z1403,Z2265,(R u128 Z3307 128)⟩,⟨⟨Z686,Z4116,Z686,Z686⟩,Z1535,(R (R Z2456 u44 44) u64 64),Z3512⟩,⟨Z933,Z1769,Z2692,Z3764⟩,⟨Z1172,Z2011,Z2841,Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3935 u126 126),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1186,Z2028,Z2849⟩,⟨⟨Z442,Z4040,Z442,Z442⟩,Z1408,Z2270,(R u128 (R Z3313 u126 126) 128)⟩,⟨⟨(R u7 Z706 7),Z4124,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1552,(R u128 Z2467 128),Z3546⟩,⟨Z952,Z1789,Z2697,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3958,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1294 u25 25) u58 58),(R (R (R Z2140 u41 41) u44 44) u58 58),Z2908⟩,⟨⟨Z496,(R Z4061 u126 126),Z496,Z496⟩,Z1424,(R Z2327 u125 125),Z3351⟩,⟨⟨Z755,(R Z4151 u126 126),Z755,Z755⟩,Z1589,Z2570,Z3615⟩,⟨Z1002,Z1841,(R Z2751 u125 125),Z3830⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3978,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1370 u123 123),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z554,Z4083,Z554,Z554⟩,(R Z1478 u125 125),Z2362,Z3390⟩,⟨Z854,Z1698,Z2621,Z3656⟩,⟨(R u70 Z1091 70),(R u6 Z1921 6),Z2776,Z3878⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4017,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1386,Z2254,(R u128 Z3245 128)⟩,⟨⟨(R u6 Z648 6),Z4101,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1506,Z2421,Z3471⟩,⟨Z902,(R Z1744 u97 97),Z2681,Z3721⟩,⟨(R u71 Z1142 71),(R u7 Z1977 7),Z2813,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3941,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1210,Z2043,Z2862⟩,⟨⟨Z466,Z4044,Z466,Z466⟩,Z1412,Z2275,Z3318⟩,⟨⟨(R u71 Z721 71),(R Z4130 u126 126),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1564,Z2483,Z3568⟩,⟨(R Z973 u52 52),Z1799,(R u61 Z2702 61),Z3789⟩⟩,⟨⟨⟨Z141,Z3965,Z141,Z141⟩,(R Z1318 u122 122),Z2156,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z519,Z4066,Z519,Z519⟩,Z1455,Z2332,Z3359⟩,⟨⟨Z771,(R Z4156 u126 126),Z771,Z771⟩,(R Z1610 u64 64),Z2583,Z3619⟩,⟨(R (R Z1051 u69 69) u81 81),Z1849,Z2755,Z3858⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3989,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1374 u123 123),Z2201,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z574,Z4087,Z574,Z574⟩,Z1482,Z2383,Z3415⟩,⟨Z863,Z1705,(R Z2641 u123 123),Z3689⟩,⟨(R u70 Z1099 70),(R u70 Z1935 70),Z2783,Z3896⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4026,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1390,Z2258,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4106,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1512,Z2427,Z3496⟩,⟨Z911,Z1749,Z2685,Z3756⟩,⟨(R u71 Z1152 71),(R u71 Z1993 71),Z2824,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3946,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u121 Z1249 121),Z2061,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z474,Z4050,Z474,Z474⟩,Z1416,Z2306,Z3327⟩,⟨⟨(R u71 Z729 71),Z4142,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1571,(R (R Z2537 u81 81) u97 97),Z3574⟩,⟨Z981,(R (R Z1823 u44 44) u52 52),Z2730,Z3816⟩⟩,⟨⟨⟨Z164,Z3969,Z164,Z164⟩,Z1322,Z2165,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z527,Z4071,Z527,Z527⟩,Z1460,Z2342,Z3376⟩,⟨⟨Z789,(R Z4160 u126 126),Z789,Z789⟩,(R u128 Z1626 128),(R Z2592 u122 122),Z3633⟩,⟨(R u6 Z1067 6),Z1880,Z2759,Z3862⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4001,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1378,(R Z2219 u123 123),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z578,Z4092,Z578,Z578⟩,Z1493,Z2401,Z3432⟩,⟨Z889,Z1716,(R Z2646 u123 123),Z3708⟩,⟨Z1105,(R u70 Z1949 70),Z2792,Z3902⟩⟩,⟨⟨⟨Z421,Z4031,Z421,Z421⟩,Z1394,Z2262,(R u128 Z3298 128)⟩,⟨⟨(R u70 Z676 70),(R Z4111 u126 126),(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1531 u126 126),Z2439,Z3508⟩,⟨Z921,Z1760,Z2689,Z3761⟩,⟨Z1163,(R u71 Z2002 71),Z2836,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3952,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1286,(R (R Z2112 u73 73) u97 97),Z2892⟩,⟨⟨Z484,Z4056,Z484,Z484⟩,Z1420,Z2317,Z3335⟩,⟨⟨Z739,Z4147,Z739,Z739⟩,Z1576,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3602⟩,⟨Z993,Z1833,Z2745,Z3826⟩⟩,⟨⟨⟨Z190,Z3974,Z190,Z190⟩,(R (R Z1346 u25 25) u59 59),(R Z2169 u122 122),(R u128 Z3096 128)⟩,⟨⟨(R Z550 u44 44),(R Z4075 u126 126),(R Z550 u44 44),(R Z550 u44 44)⟩,Z1468,Z2348,Z3384⟩,⟨⟨Z847,(R Z4165 u126 126),Z847,Z847⟩,(R (R Z1661 u41 41) u49 49),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3647⟩,⟨(R u6 Z1074 6),(R (R Z1901 u69 69) u97 97),Z2767,Z3868⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4011 u126 126),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1382,Z2250,Z3178⟩,⟨⟨Z622,Z4097,Z622,Z622⟩,Z1499,Z2416,Z3439⟩,⟨(R Z896 u81 81),Z1736,Z2677,Z3715⟩,⟨(R u7 Z1127 7),(R u7 Z1965 7),Z2806,Z3907⟩⟩,⟨⟨⟨Z433,Z4035,Z433,Z433⟩,Z1404,Z2266,(R u128 Z3309 128)⟩,⟨⟨(R u7 Z691 7),Z4117,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1539,(R (R Z2458 u44 44) u64 64),Z3514⟩,⟨Z942,Z1772,Z2693,Z3775⟩,⟨Z1174,Z2016,Z2843,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R Z3936 u126 126),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,Z1200,Z2033,Z2850⟩,⟨⟨Z443,Z4041,Z443,Z443⟩,Z1409,Z2272,(R u128 (R Z3314 u126 126) 128)⟩,⟨⟨(R u71 Z714 71),Z4125,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1558,(R u128 Z2477 128),Z3563⟩,⟨Z954,(R Z1794 u97 97),Z2698,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3960,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1295 u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u121 Z2942 121)⟩,⟨⟨Z506,Z4062,Z506,Z506⟩,Z1426,(R Z2328 u125 125),Z3352⟩,⟨⟨Z758,Z4152,Z758,Z758⟩,Z1590,Z2573,Z3616⟩,⟨Z1003,Z1846,(R Z2752 u125 125),Z3831⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3979,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1371 u123 123),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z560,Z4084,Z560,Z560⟩,(R Z1479 u125 125),(R Z2379 u126 126),Z3410⟩,⟨Z856,Z1699,Z2624,Z3658⟩,⟨(R u70 Z1093 70),(R u6 Z1923 6),Z2778,Z3879⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4019,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1387,Z2255,(R u128 Z3246 128)⟩,⟨⟨(R u6 Z650 6),Z4102,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1508,Z2422,Z3472⟩,⟨Z903,Z1745,Z2682,Z3722⟩,⟨(R u71 Z1144 71),(R u7 Z1978 7),Z2817,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3942,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1213,Z2049,Z2863⟩,⟨⟨(R Z468 u73 73),(R Z4046 u126 126),(R Z468 u73 73),(R Z468 u73 73)⟩,Z1413,Z2276,Z3319⟩,⟨⟨(R u71 Z723 71),Z4131,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1566,(R u121 Z2516 121),Z3569⟩,⟨(R Z975 u52 52),Z1803,Z2703,Z3791⟩⟩,⟨⟨⟨Z161,Z3966,Z161,Z161⟩,(R Z1319 u122 122),Z2158,Z3052⟩,⟨⟨(R Z521 u73 73),Z4067,(R Z521 u73 73),(R Z521 u73 73)⟩,Z1456,Z2335,Z3372⟩,⟨⟨Z772,Z4157,Z772,Z772⟩,(R Z1611 u64 64),(R Z2588 u122 122),Z3620⟩,⟨(R (R Z1053 u69 69) u81 81),Z1850,Z2756,Z3859⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3991,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1375,Z2203,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z575,(R Z4088 u126 126),Z575,Z575⟩,Z1485,Z2387,Z3417⟩,⟨Z868,Z1707,(R Z2642 u123 123),Z3690⟩,⟨(R u70 Z1100 70),(R u70 Z1938 70),Z2785,Z3897⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4027,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1391,Z2259,(R u128 Z3295 128)⟩,⟨⟨(R u70 Z668 70),Z4107,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1513,Z2433,Z3500⟩,⟨Z913,Z1751,Z2686,Z3758⟩,⟨(R u71 Z1153 71),(R u71 Z1997 71),Z2830,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3947,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u121 Z1255 121),(R u121 Z2093 121),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z477,Z4051,Z477,Z477⟩,Z1417,Z2311,Z3328⟩,⟨⟨(R u71 Z730 71),Z4143,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1572,Z2541,Z3575⟩,⟨Z984,(R (R Z1824 u44 44) u52 52),Z2736,Z3817⟩⟩,⟨⟨⟨Z187,Z3970,Z187,Z187⟩,Z1339,(R Z2166 u122 122),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z528,Z4072,Z528,Z528⟩,Z1462,Z2343,Z3378⟩,⟨⟨(R u1 Z795 1),Z4161,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u128 Z1629 128),(R Z2593 u122 122),Z3635⟩,⟨(R u6 Z1069 6),Z1886,Z2760,Z3863⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4003,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1379,(R Z2220 u123 123),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z579,Z4094,Z579,Z579⟩,Z1494,Z2409,Z3433⟩,⟨(R Z892 u81 81),Z1730,Z2674,Z3710⟩,⟨(R u7 Z1116 7),(R u70 Z1950 70),(R Z2800 u126 126),Z3903⟩⟩,⟨⟨⟨Z424,Z4032,Z424,Z424⟩,Z1395,Z2263,(R u128 Z3299 128)⟩,⟨⟨(R u70 Z677 70),Z4112,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1533 u126 126),Z2444,Z3509⟩,⟨Z929,Z1763,Z2690,Z3762⟩,⟨Z1168,(R u71 Z2003 71),Z2837,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3953,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1291 u25 25) u58 58),Z2117,(R u128 Z2896 128)⟩,⟨⟨Z490,Z4057,Z490,Z490⟩,Z1421,(R Z2323 u125 125),Z3337⟩,⟨⟨Z745,Z4148,Z745,Z745⟩,Z1578,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3610⟩,⟨Z998,Z1836,(R Z2747 u125 125),Z3827⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3975 u126 126),(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1347 u59 59),Z2170,(R u128 Z3097 128)⟩,⟨⟨(R Z551 u44 44),Z4076,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1471,Z2353,Z3385⟩,⟨⟨Z849,Z4166,Z849,Z849⟩,Z1693,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3652⟩,⟨(R u6 Z1076 6),(R u6 Z1915 6),Z2768,Z3874⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4013,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1383,Z2251,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z4098,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1500,Z2418,Z3443⟩,⟨Z898,(R Z1741 u97 97),Z2678,Z3716⟩,⟨(R u7 Z1129 7),(R u7 Z1967 7),Z2807,Z3908⟩⟩,⟨⟨⟨Z434,Z4036,Z434,Z434⟩,Z1405,Z2267,(R u128 Z3310 128)⟩,⟨⟨(R u7 Z694 7),Z4118,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1540,(R (R Z2460 u44 44) u64 64),Z3515⟩,⟨(R Z947 u81 81),Z1777,Z2694,Z3776⟩,⟨Z1178,Z2019,Z2844,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z35,Z3937,Z35,Z35⟩,Z1202,Z2034,Z2857⟩,⟨⟨Z459,Z4042,Z459,Z459⟩,Z1410,Z2273,(R u128 (R Z3316 u126 126) 128)⟩,⟨⟨(R u71 Z717 71),Z4127,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1560,(R u128 Z2478 128),Z3564⟩,⟨Z957,(R Z1795 u97 97),Z2699,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3962,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1316,(R (R Z2143 u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨Z507,Z4064,Z507,Z507⟩,Z1427,Z2329,Z3353⟩,⟨⟨Z760,Z4153,Z760,Z760⟩,Z1595,Z2579,Z3617⟩,⟨Z1039,Z1847,Z2753,Z3832⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3983,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1372 u123 123),(R (R Z2195 u44 44) u59 59),(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z563,Z4085,Z563,Z563⟩,(R Z1480 u125 125),(R Z2381 u126 126),Z3412⟩,⟨Z858,Z1701,Z2627,Z3661⟩,⟨(R u70 Z1095 70),(R u6 Z1924 6),Z2780,Z3881⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4022,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1388,Z2256,(R u128 Z3247 128)⟩,⟨⟨(R u6 Z651 6),Z4103,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1509,Z2424,Z3479⟩,⟨Z905,Z1746,Z2683,Z3724⟩,⟨(R u71 Z1148 71),(R u71 Z1988 71),Z2818,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3943,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1214,Z2054,Z2875⟩,⟨⟨(R Z469 u73 73),Z4047,(R Z469 u73 73),(R Z469 u73 73)⟩,Z1414,Z2303,Z3320⟩,⟨⟨(R u71 Z726 71),Z4140,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1567,(R u121 Z2519 121),Z3570⟩,⟨(R Z976 u52 52),(R (R Z1820 u44 44) u52 52),(R u61 Z2709 61),Z3792⟩⟩,⟨⟨⟨Z162,Z3967,Z162,Z162⟩,(R Z1320 u122 122),Z2161,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z522 u73 73),Z4069,(R Z522 u73 73),(R Z522 u73 73)⟩,Z1457,Z2340,Z3373⟩,⟨⟨Z784,Z4158,Z784,Z784⟩,(R Z1612 u64 64),(R Z2589 u122 122),Z3629⟩,⟨(R (R Z1056 u69 69) u81 81),Z1851,Z2757,Z3860⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3995,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1376,Z2211,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z576,Z4090,Z576,Z576⟩,Z1488,Z2388,Z3424⟩,⟨Z882,Z1710,(R Z2644 u123 123),Z3696⟩,⟨(R u70 Z1102 70),(R u70 Z1944 70),Z2786,Z3898⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4028,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1392,Z2260,(R u128 Z3296 128)⟩,⟨⟨(R u70 Z670 70),Z4108,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1529 u126 126),Z2435,Z3501⟩,⟨Z916,Z1754,Z2687,Z3759⟩,⟨(R u71 Z1155 71),(R u71 Z1999 71),Z2833,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3948,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1269,(R u121 Z2096 121),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z478,Z4053,Z478,Z478⟩,Z1418,Z2313,Z3331⟩,⟨⟨(R u71 Z732 71),(R Z4145 u126 126),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1573,Z2560,Z3579⟩,⟨Z986,(R (R Z1825 u44 44) u52 52),Z2738,Z3823⟩⟩,⟨⟨⟨Z188,Z3971,Z188,Z188⟩,(R (R Z1344 u25 25) u59 59),(R Z2167 u122 122),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z529,Z4073,Z529,Z529⟩,Z1465,Z2345,Z3380⟩,⟨⟨(R (R Z814 u25 25) u49 49),(R Z4163 u126 126),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R u128 Z1633 128),Z2594,Z3641⟩,⟨(R u6 Z1071 6),Z1892,Z2764,Z3864⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4005,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1380,(R Z2221 u123 123),(R u61 Z3166 61)⟩,⟨⟨(R Z604 u5 5),Z4095,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1496,Z2411,Z3434⟩,⟨(R Z894 u81 81),Z1731,Z2675,Z3712⟩,⟨(R u7 Z1118 7),Z1952,(R Z2801 u126 126),Z3904⟩⟩,⟨⟨⟨Z425,Z4033,Z425,Z425⟩,Z1402,Z2264,(R u128 Z3300 128)⟩,⟨⟨(R u70 Z679 70),Z4113,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1534,Z2450,Z3510⟩,⟨Z931,Z1768,Z2691,Z3763⟩,⟨Z1170,(R u71 Z2004 71),Z2840,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3954,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1292 u25 25) u58 58),Z2135,(R u128 Z2902 128)⟩,⟨⟨Z493,Z4058,Z493,Z493⟩,Z1422,(R Z2325 u125 125),Z3339⟩,⟨⟨Z749,Z4149,Z749,Z749⟩,Z1579,(R (R Z2567 u52 52) u58 58),Z3613⟩,⟨Z1000,Z1837,(R Z2748 u125 125),Z3828⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3976 u126 126),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1354,Z2188,Z3098⟩,⟨⟨(R Z552 u44 44),Z4078,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1476 u125 125),Z2356,Z3386⟩,⟨⟨Z850,(R Z4167 u126 126),Z850,Z850⟩,Z1695,(R (R Z2619 u52 52) u59 59),Z3653⟩,⟨(R u6 Z1077 6),(R u6 Z1918 6),Z2770,Z3875⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4015,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1384,Z2252,Z3211⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z4099,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1502,Z2419,Z3469⟩,⟨Z899,(R Z1742 u97 97),Z2679,Z3718⟩,⟨(R u7 Z1130 7),(R u7 Z1968 7),Z2811,Z3909⟩⟩,⟨⟨⟨Z437,Z4037,Z437,Z437⟩,Z1406,Z2268,(R u128 (R Z3311 u126 126) 128)⟩,⟨⟨(R u7 Z703 7),(R Z4121 u126 126),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1541,(R (R Z2461 u44 44) u64 64),Z3539⟩,⟨(R Z950 u81 81),Z1778,Z2695,Z3778⟩,⟨Z1181,Z2022,Z2846,Z3932⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p974528 ok974528)
